#!/usr/bin/env python3
"""Independent exact verifier for the audit of psound-crosslength-506.md.

#506, milestone 2, leaf O7, exactly epsilon = 1/20.

Standard library only.  Every decision is an integer or Fraction
comparison; there is no floating point anywhere.  Written from scratch
(no code shared with docs/research/verify_506_psound_crosslength.py).

It checks finite instances, exact counterexamples and exact constant
arithmetic only.  It does not check any analytical proof.
"""
from fractions import Fraction
from itertools import product

FAILED = []


def check(label, cond):
    print(("[ok] " if cond else "[FAIL] ") + label)
    if not cond:
        FAILED.append(label)


def ln_small_bounds(x, terms=60):
    """Certified lower/upper bounds for ln x, 1 < x <= 5, via the atanh series.

    ln x = 2 atanh((x-1)/(x+1)) = 2 sum_{k>=0} y^(2k+1)/(2k+1), y=(x-1)/(x+1).
    The tail after N terms is bounded by the geometric majorant.
    """
    y = Fraction(x - 1, x + 1)
    partial = Fraction(0)
    for k in range(terms):
        partial += y ** (2 * k + 1) / (2 * k + 1)
    lower = 2 * partial
    k = terms
    term = 2 * y ** (2 * k + 1) / (2 * k + 1)
    tail = term / (1 - y * y)
    return lower, lower + tail


def ln_bounds(x):
    """Certified bounds for ln x, x >= 2: halve down to (1,5] and add ln 2."""
    x = Fraction(x)
    shifts = 0
    while x > 5:
        x /= 2
        shifts += 1
    lo, hi = ln_small_bounds(x)
    lo2, hi2 = ln_small_bounds(2)
    return lo + shifts * lo2, hi + shifts * hi2


# ------------------------------------------------------------------ A
print("== [A] ln 2 bracket by the alternating harmonic series (independent method) ==")
N = 2000
s = Fraction(0)
for k in range(1, N + 1):
    s += Fraction((-1) ** (k + 1), k)
# alternating series with decreasing terms: S_2001 <= ln2 <= S_2000
s_next = s + Fraction((-1) ** (N + 2), N + 1)
check("[A] 69/100 < ln 2 < 7/10 (S_2001 <= ln2 <= S_2000)",
      Fraction(69, 100) < s_next and s < Fraction(7, 10))


# ------------------------------------------------------------------ B
print("== [B] Lemma A: |D/h - D'/m| in {0} u [1/lcm, 1] (independent exhaustive search) ==")
def count_pattern(w, offsets, pattern):
    n = len(w)
    return sum(1 for x in range(n)
               if all(w[(x + t) % n] == c for t, c in zip(offsets, pattern)))


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


checked = 0
bad = None
# binary words h,m = 2..5, r <= 3 ; ternary words h,m = 2..4, r <= 2
for alphabet, hmax, rmax in (("AC", 5, 3), ("ACG", 4, 2)):
    for h in range(2, hmax + 1):
        for m in range(2, hmax + 1):
            lcm = h * m // gcd(h, m)
            g = gcd(h, m)
            for S in ("".join(p) for p in product(alphabet, repeat=h)):
                for gg in ("".join(p) for p in product(alphabet, repeat=m)):
                    for r in range(1, rmax + 1):
                        if r > min(h, m):
                            continue
                        for offsets in product(range(min(h, m)), repeat=r):
                            if len(set(offsets)) != r:
                                continue
                            for pattern in product(alphabet, repeat=r):
                                ds = count_pattern(S, offsets, pattern)
                                dg = count_pattern(gg, offsets, pattern)
                                diff = Fraction(ds, h) - Fraction(dg, m)
                                checked += 1
                                if diff != 0:
                                    if abs(diff) < Fraction(1, lcm):
                                        bad = (S, gg, offsets, pattern)
                                    num = abs(m * ds - h * dg)
                                    if num < g:
                                        bad = ("gcd", S, gg, offsets, pattern)
check(f"[B] {checked} independent exact comparisons (binary h,m<=5 r<=3; ternary h,m<=4 r<=2), no violation",
      bad is None)

# ------------------------------------------------------------------ C
print("== [C] Proposition B2: normalised order-2 spectra do not separate lengths ==")
S4 = "AACC"
G8 = "AAACCCAC"


def pair_matrix(w):
    m = {}
    for x in range(len(w)):
        key = (w[x], w[(x + 1) % len(w)])
        m[key] = m.get(key, 0) + 1
    return m


def kgram_matrix(w, k):
    m = {}
    for x in range(len(w)):
        key = tuple(w[(x + j) % len(w)] for j in range(k))
        m[key] = m.get(key, 0) + 1
    return m


def is_primitive(w):
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and all(w[i] == w[i % d] for i in range(n)):
            return False
    return True


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


ps, pg = pair_matrix(S4), pair_matrix(G8)
check("[C] |S| = 4 != 8 = |g|", len(S4) != len(G8))
check("[C] both primitive", is_primitive(S4) and is_primitive(G8))
check("[C] pair multiset of g is exactly twice that of S",
      all(pg.get(k, 0) == 2 * v for k, v in ps.items())
      and all(ps.get(k, 0) * 2 == v for k, v in pg.items()))
check("[C] normalised order-2 spectra agree",
      all(Fraction(ps.get(k, 0), 4) == Fraction(pg.get(k, 0), 8) for k in set(ps) | set(pg)))
check("[C] normalised order-3 spectra differ",
      {k: Fraction(v, 4) for k, v in kgram_matrix(S4, 3).items()}
      != {k: Fraction(v, 8) for k, v in kgram_matrix(G8, 3).items()})

# ------------------------------------------------------------------ D
print("== [D] Proposition B3: reads alone cannot recover h (S = AACC, g = AAACCCAC, L = 2) ==")
fibre = [w for w in ("".join(p) for p in product("ACGT", repeat=4)) if pair_matrix(w) == ps]
check("[D] length-2 spectrum fibre of S over DNA words of length 4 is exactly its rotation class",
      set(fibre) == rotations(S4))
check("[D] g is primitive and |S| != |g|", is_primitive(G8) and len(S4) != len(G8))


# exact read laws at L = 2: q_W(y) = (1/|W|) sum_p K(W_p,y0) K(W_{p+1},y1)
Kmatch, Kmis = Fraction(19, 20), Fraction(1, 60)


def KK(a, b):
    return Kmatch if a == b else Kmis


def q2(W, y):
    h = len(W)
    return sum(KK(W[p], y[0]) * KK(W[(p + 1) % h], y[1]) for p in range(h)) / h


check("[D] q_S = q_g exactly for all 16 length-2 read words",
      all(q2(S4, y) == q2(G8, y) for y in product("ACGT", repeat=2)))

# ------------------------------------------------------------------ E
print("== [E] Remark A2 / Lemma C: E[raw k-mer frequency] is the NOISY law, not D_w(S)/h ==")
# S = AACC, L = 2, k = 2, w = AA
noisy_AA = sum(Fraction(1, 4) * KK(u, "A") * KK(v, "A") for (u, v) in
               [("A", "A"), ("A", "C"), ("C", "C"), ("C", "A")])
check("[E] E[P_hat(AA)] = 841/3600 (exact)", noisy_AA == Fraction(841, 3600))
check("[E] D_AA(S)/h = 1/4 and the bias is 59/3600 (exact)",
      Fraction(ps[("A", "A")], 4) == Fraction(1, 4) and Fraction(1, 4) - noisy_AA == Fraction(59, 3600))
# p_max = 1/4 <= 1/L = 1/2; g = S is a rotation of the truth; so Theorem D's
# completeness bullet applies, yet for U >= 3 (tau <= 1/72) and n >= 2^36:
Gp, C0 = 2 ** 20, 2 ** 60
n0 = 2 ** 36
check("[E] U >= 3 at n = 2^36, L = 2 (so tau <= 1/72)",
      Gp * 3 ** 4 * 3 <= n0 * 2)
check("[E] Var(P_hat) = P(1-P)/n <= 1/n exactly at L = k = 2, P = 841/3600",
      noisy_AA * (1 - noisy_AA) <= 1)
check("[E] Chebyshev: Pr[accept g=S] <= 160000/n <= 1/8 at n = 2^36",
      Fraction(160000, n0) <= Fraction(1, 8))
check("[E] while Theorem D claims >= 1 - 2^-3 = 7/8: contradiction", Fraction(160000, n0) < Fraction(7, 8))

# ------------------------------------------------------------------ F
print("== [F] Theorem D constants (the parts the verifier checks) ==")
cB = Fraction(1, 52500)
check("[F] C_0 c_B >= G'", C0 * cB >= Gp)
check("[F] G' u/192 >= (u+19) ln 2 at u = 3 (using ln2 < 7/10)",
      Fraction(Gp * 3, 192) >= 22 * Fraction(7, 10))
check("[F] G' u/8704 >= (u+17) ln 2 at u = 3 (using ln2 < 7/10)",
      Fraction(Gp * 3, 8704) >= 20 * Fraction(7, 10))
check("[F] 2 tau = 1/(4U^2) < 1/U^2", Fraction(2, 8) < 1)
check("[F] L(L-1) + L = L^2", all(l * (l - 1) + l == l * l for l in range(2, 300)))
check("[F] B <= U implies 1/(B U) >= 1/U^2", all(Fraction(1, b * uu) >= Fraction(1, uu * uu)
                                                for b in range(2, 60) for uu in range(b, 120)))
# the missing hypothesis U >= L: it is not forced by the imported N* bounds.
# X5(3): N* >= 10^-8 L(u+ln L).  If N* is at that lower bound (nothing imported
# excludes it), then at n = C_0 N* with L = 1000, u = 3:
Lq = 1000
lnlo, lnhi = ln_bounds(Lq)
check("[F] certified ln 1000 bounds", Fraction(69, 10) < lnlo and lnhi < 7)
n_low = C0 * Fraction(1, 10 ** 8) * Lq * (3 + lnlo)
check("[F] at L = 1000, u = 3, n = C_0 * 10^-8 L (u + ln L) gives U < L (n < G' L^3 u)",
      n_low < Gp * Lq ** 3 * 3)

# ------------------------------------------------------------------ G
print("== [G] Proposition E: the variance step is wrong, the obstruction survives ==")
f_match, f_mis = Fraction(19, 20), Fraction(1, 60)


def pair_count_moments(S, L):
    h = len(S)
    f = {c: (f_match if c == "A" else f_mis) for c in "ACGT"}
    EX = Fraction(0)
    EX2 = Fraction(0)
    for p in range(h):
        for j in range(L - 1):
            EX += f[S[(p + j) % h]] * f[S[(p + j + 1) % h]]
            for j2 in range(L - 1):
                pos = {j: S[(p + j) % h], j + 1: S[(p + j + 1) % h],
                       j2: S[(p + j2) % h], j2 + 1: S[(p + j2 + 1) % h]}
                pr = Fraction(1)
                for c in pos.values():
                    pr *= f[c]
                EX2 += pr
    return EX / h, EX2 / h


grid = []
for m in range(2, 21):
    for L in range(2, min(m, 9) + 1):
        S = "A" * m + "C" * (m + 1)
        EX, EX2 = pair_count_moments(S, L)
        grid.append((m, L, EX2 - EX * EX))
check("[G] exact Var(X) >= L^2/100 on the grid m = 2..20, L = 2..min(m,9)",
      all(v >= Fraction(L * L, 100) for (m, L, v) in grid))
check("[G] exact Var(X) >= L^2/30 on the smaller grid m = 2..6, L = 2..m",
      all(v >= Fraction(L * L, 30) for (m, L, v) in grid if m <= 6 and L <= m))
# the claimed consequence Var(P_hat) >= L/(100n) is impossible: Var(P_hat) <= 1/(4n)
check("[G] Var(P_hat) <= 1/(4n) always, so L/(100n) fails for L > 25 (exact at L = 100)",
      Fraction(1, 4) < Fraction(100, 100))
# exact mixture constant: Delta = (L-1)((19/20)^2-(1/60)^2) = (L-1)*3248/3600
delta_exact = f_match ** 2 - f_mis ** 2
check("[G] Delta = 3248/3600, not 3249/3600 (the note forgets (1/60)^2)",
      delta_exact == Fraction(3248, 3600) and delta_exact != Fraction(3249, 3600))
c2 = delta_exact ** 2 / 16
# rigorous obstruction bound: E <= n/(64 U^4 c2) and n/U^4 < 16 G'u/L
# => E < G'u/(8 c2 L); at L = 2^22, u = 3 this is below 8*(69/100) < 8 ln 2
Lbig = 2 ** 22
bound = Fraction(Gp * 3, 8 * c2 * Lbig)
check("[G] E < G'u/(8 c2 L) at L = 2^22, u = 3 is below 8*69/100",
      bound < Fraction(8 * 69, 100))
req = 8 * Lbig * c2 * 8 * Fraction(69, 100) / 3
check("[G] required G' at L = 2^22 exceeds 2^20", req > Gp)
# verifier constant mismatch: the shipped verifier uses V0 = 3L/20, the note L/100
check("[G] shipped verifier V0 = 3L/20 differs from the note's V0 = L/100",
      Fraction(3, 20) != Fraction(1, 100))

# ------------------------------------------------------------------ H
print("== [H] Proposition H: the threshold L > 2150 is not exact ==")
lam4 = Fraction(14, 15) ** 4


def ratio(L):
    B = 2 * L
    n = C0 * cB * B ** 4 * 3 / L
    tau2 = Fraction(18, 10) * L ** 3 * 5 / n
    q = Fraction(2, B * B)
    return lam4 * q * q / tau2


first = next(L for L in range(2, 10 ** 5) if ratio(L) < 1)
check("[H] first L with ratio < 1 is 2172 (not 2151)", first == 2172)
check("[H] ratio > 1 at L = 2151, so '< 1 for L > 2150' is false", ratio(2151) > 1)

# ------------------------------------------------------------------ I
print("== [I] Section 5.1: the KL chain is missing a factor 1/L ==")
bound_L = C0 * cB * 2 * (Fraction(14, 15) ** 2)
check("[I] n KL >= C_0 c_B 2 lambda^2 u / L, so the chain needs L <= C_0 c_B 2 lambda^2",
      bound_L == Fraction(2 ** 60 * 392, 52500 * 225))
check("[I] C_0 c_B 2 lambda^2 < 2^46 and > 2^45 (exact threshold ~ 3.83e13)",
      2 ** 45 < bound_L < 2 ** 46)
check("[I] the displayed chain n KL >= C_0 c_B 2 lambda^2 u (without /L) is false for L = 2^46",
      Fraction(2 ** 60 * 392, 52500 * 225) < 2 ** 46)

# ------------------------------------------------------------------ J
print("== [J] Theorem F: the identity holds; the KEY-L 'consistency' pairing does not ==")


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
check(f"[J] {instances} independent exact instances of DeltaVar = 2 sum (L-t) n_t/(hm) and the quantum",
      ok_identity)
check("[J] the shipped verifier's instance count 14296 is reproduced", instances == 14296)
# the pairing n_{L-t} = n_t is NOT implied by g's symmetry alone
S, g, L = "AAACCC", "AACC", 4
nt = [L * Cpair(S, t, "A") - len(S) * Cpair(g, t, "A") for t in range(1, L)]
check("[J] counterexample to 'cyclic symmetry of g gives n_{L-t} = n_t': n_1 = 2, n_3 = -6",
      nt[0] == 2 and nt[2] == -6)
# under Dmax < 1/(2h) the pairing does hold (PER-S); but the factor (L/h^2) is wrong
Sb, gb, Lb, ab = "AAACACCACC", "AACACC", 6, "A"
ntb = [Lb * Cpair(Sb, t, ab) - len(Sb) * Cpair(gb, t, ab) for t in range(1, Lb)]
dvar = window_var(Sb, Lb, ab) - window_var(gb, Lb, ab)
check("[J] Dmax instance: DeltaVar = (1/h) sum n_t, and (L/h^2) sum n_t is different",
      sum(ntb) != 0 and dvar == Fraction(1, len(Sb)) * sum(ntb)
      and dvar != Fraction(Lb, len(Sb) ** 2) * sum(ntb))

# ------------------------------------------------------------------ K
print("== [K] Proposition G: a primitive zero instance at |g| > L ==")
check("[K] Var_t^S(C_a) = Var_t^g(C_a) for every a at L = 2 (exact)",
      all(window_var(S4, 2, a) == window_var(G8, 2, a) for a in "ACGT"))
check("[K] both primitive, p equal",
      is_primitive(S4) and is_primitive(G8)
      and all(Fraction(letter_count(S4, a), 4) == Fraction(letter_count(G8, a), 8) for a in "ACGT"))

# ------------------------------------------------------------------ L
print("== [L] the recommended repair: deconvolve the k-mer counts, G' = 2^23 ==")
# K = (14/15) I + (1/60) J  =>  K^{-1} = (15/14) I - (1/56) J ; max abs column sum 31/28
ident = Fraction(1)
check("[L] K^{-1} = (15/14) I - (1/56) J reproduces K K^{-1} = I (4x4, exact)",
      all(sum(KK(a, c) * ((Fraction(15, 14) if c == b else 0) - Fraction(1, 56))
              for c in "ACGT") == (ident if a == b else 0) for a in "ACGT" for b in "ACGT"))
check("[L] max absolute column sum of K^{-1} is 31/28",
      max(sum(abs((Fraction(15, 14) if c == b else 0) - Fraction(1, 56)) for c in "ACGT")
          for b in "ACGT") == Fraction(31, 28))
check("[L] variance inflation for k <= 9: (31/28)^18 < 7", (Fraction(31, 28)) ** 18 < 7)
check("[L] G' = 2^23 dominates 7 * 2^20", 7 * Gp <= 2 ** 23)

print()
if FAILED:
    print("FAILED:", FAILED)
    raise SystemExit(1)
print("OK: all psound-crosslength audit checks passed")
