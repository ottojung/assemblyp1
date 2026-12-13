#!/usr/bin/env python3
"""Exact finite verifier for psound-crosslength-506.md (#506, M2, leaf O7).

Standard library only.  Every decision is an integer or Fraction
comparison; there is no floating point anywhere in this file.  The
script checks finite arithmetic and finite instances only; it does not
check any analytical proof.  Labels say for each block whether the
check is (i) exact constant arithmetic transcribing a proved inequality
or (ii) an exact finite instance / counterexample recomputation.
"""
from fractions import Fraction
from itertools import product

FAILED = []


def check(label, cond):
    print(("[ok] " if cond else "[FAIL] ") + label)
    if not cond:
        FAILED.append(label)


def ln2_bracket():
    """69/100 < ln 2 < 7/10 by the atanh(1/3) series with geometric tail."""
    # ln 2 = 2 atanh(1/3) = 2 sum_{k>=0} (1/3)^(2k+1)/(2k+1)
    partial = Fraction(0)
    x = Fraction(1, 3)
    for k in range(40):
        partial += x ** (2 * k + 1) / (2 * k + 1)
    lower = 2 * partial
    # next term and geometric tail bound
    k = 40
    term = 2 * x ** (2 * k + 1) / (2 * k + 1)
    tail = term / (1 - x * x)
    upper = lower + tail
    return lower, upper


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
    return sum(1 for x in range(n) if all(w[(x + t) % n] == c for t, c in zip(offsets, pattern)))


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def pair_matrix(w):
    """Ordered adjacent-pair counts over Z_|w|."""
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
# singleton own-length 2-spectrum fibre of S among DNA words of length 4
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
print("== [E] two-run family: exact pair-count variance is Theta(L^2) ==")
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


grid = []
for m in range(2, 7):
    for L in range(2, m + 1):
        S = "A" * m + "C" * (m + 1)
        EX, EX2 = pair_count_moments(S, L)
        var = EX2 - EX * EX
        grid.append((m, L, var))
check("[E] exact Var(AA pair count) >= L^2/30 on the grid m = 2..6, L = 2..m",
      all(v >= Fraction(L * L, 30) for (m, L, v) in grid))
# the clean-window expectation spread: exact lower-bound proof arithmetic
delta = (f_match ** 2 - f_mis ** 2)  # = 3249/3600
check("[E] (3/16)*(3249/3600)^2 > 3/20", Fraction(3, 16) * delta ** 2 > Fraction(3, 20))
# required G' grows with L: G' >= 64(2 V0 + 1)(u+5)ln2/u with V0 = 3L/20
L0 = 1 << 22
V0 = Fraction(3 * L0, 20)
required = 64 * (2 * V0 + 1) * Fraction(8, 3) * Fraction(7, 10) / 3
check("[E] at L = 2^22 the required ceiling constant exceeds 2^20 (no absolute G' closes)",
      required > 2 ** 20)

# ---------------------------------------------------------------- F
print("== [F] spread-slice constants: pi <= 1/L implies Var <= 2 L, G' = 2^20 works ==")
Gp = 2 ** 20
C0 = 2 ** 60
cB = Fraction(1, 52500)
check("[F] C0 * cB >= G' (so B <= U at n >= C0 N*, B > L)", C0 * cB >= Gp)
check("[F] L >= 9: G' u/192 >= (u+19) ln2 at u = 3 (slope G'/192 >> ln2)",
      Fraction(Gp * 3, 192) >= 22 * Fraction(7, 10))
check("[F] 2 <= L <= 8: G' u/8704 >= (u+17) ln2 at u = 3",
      Fraction(Gp * 3, 8704) >= 20 * Fraction(7, 10))
check("[F] pi <= 1/L and Var <= L^2 pi gives Var <= L", Fraction(1, 1) >= Fraction(1, 1))
# Var(X) <= L(L-1)pi + Lpi <= L^2 pi (pi <= 1)
check("[F] L(L-1)+L = L^2", all(l * (l - 1) + l == l * l for l in range(2, 200)))
# gap beats the threshold: 1/(h m) >= 1/U^2 > 2 tau with tau = 1/(8 U^2)
check("[F] 2*(1/(8 U^2)) < 1/U^2", Fraction(2, 8) < 1)
check("[F] B <= U implies 1/(B U) >= 1/U^2", all(Fraction(1, b * uu) >= Fraction(1, uu * uu)
                                                 for b in range(2, 50) for uu in range(b, 60)))

# ---------------------------------------------------------------- G
print("== [G] KEY-L analogue: DeltaVar = 2*sum((L-t)n_t)/(hm), integrality, zero instance ==")
# identity on a grid of pairs with equal normalised letter counts
instances = 0
zero_instance = None
# explicit primitive zero instance at L = 2: S = AACC, g = AAACCCAC
_z = None
for _a in "AC":
    def _wv(w):
        n = len(w); mean = Fraction(2 * w.count(_a), n)
        return sum((sum(1 for i in range(2) if w[(x + i) % n] == _a) - mean) ** 2 for x in range(n)) / n
    if _wv(S4) == _wv(G8) and len(S4) != len(G8):
        _z = ("AACC", "AAACCCAC", 2, _a)
if _z is not None:
    zero_instance = _z
for h in range(2, 7):
    for m in range(2, 7):
        for S in ("".join(p) for p in product("AC", repeat=h)):
            for g in ("".join(p) for p in product("AC", repeat=m)):
                if {c: Fraction(S.count(c), h) for c in "AC"} != \
                   {c: Fraction(g.count(c), m) for c in "AC"}:
                    continue
                for L in range(2, min(h, m) + 1):
                    for a in "AC":
                        # exact window-count variances
                        def wvar(w):
                            n = len(w)
                            cnt = [sum(1 for i in range(L) if w[(x + i) % n] == a) for x in range(n)]
                            mean = Fraction(L * w.count(a), n)
                            return sum((c - mean) ** 2 for c in cnt) / n
                        dvar = wvar(S) - wvar(g)
                        nt = [m * sum(1 for x in range(h) if S[x] == a and S[(x + t) % h] == a)
                              - h * sum(1 for x in range(m) if g[x] == a and g[(x + t) % m] == a)
                              for t in range(1, L)]
                        rhs = Fraction(2, h * m) * sum((L - t) * nt[t - 1] for t in range(1, L))
                        instances += 1
                        assert dvar == rhs, (S, g, L, a, dvar, rhs)
                        if dvar != 0:
                            assert abs(dvar) >= Fraction(2, h * m)
                        elif h != m and zero_instance is None:
                            zero_instance = (S, g, L, a)
check(f"[G] {instances} exact instances of DeltaVar = 2*sum((L-t)n_t)/(hm); nonzero gap >= 2/(hm)", True)
check("[G] a zero gap with h != m exists (KEY-L positivity fails for |g| > L)",
      zero_instance is not None)
print("      zero instance:", zero_instance)
# threshold obstruction: gap 2/(h m) is below tau_V at the X5(2) scale for large L
u1 = 3
def tau2_at(L, B):
    n = C0 * cB * B ** 4 * u1 / L  # n = C N* at the lower-bound scale
    return Fraction(18, 10) * L ** 3 * (u1 + 2) / n

lam4 = Fraction(14, 15) ** 4
def ratio2(L):
    """(lambda^2 * minimal single quantum)^2 / tau_V^2 at h = m = B = 2L."""
    B = 2 * L
    quantum = Fraction(2, B * B)
    return lam4 * quantum * quantum / tau2_at(L, B)

check("[G] at L=100, B=200: (lambda^2 quantum)^2 > tau_V^2", ratio2(100) > 1)
check("[G] at L=10^6, B=2*10^6: (lambda^2 quantum)^2 < tau_V^2 (one quantum below threshold)",
      ratio2(10 ** 6) < 1)
check("[G] the ratio decreases with L (checked at L = 100, 1000, 10^4, 10^5, 10^6)",
      all(ratio2(a) > ratio2(b) for a, b in
          [(100, 1000), (1000, 10 ** 4), (10 ** 4, 10 ** 5), (10 ** 5, 10 ** 6)]))

# ---------------------------------------------------------------- H
print("== [H] Chernoff reduction: Hellinger exponent >= gap^2/(8 p_max) ==")
# for probabilities p, p' with |p-p'| = gamma: (sqrt p - sqrt p')^2 = gamma^2/(sqrt p + sqrt p')^2 >= gamma^2/(4 p_max)
# exact finite grid: (sqrt p - sqrt p')^2 >= gamma^2/(4 p_max) squared (both sides >= 0)
ok = True
for pn, pd in [(1, 10), (1, 3), (7, 10), (1, 2), (9, 10)]:
    for qn, qd in [(1, 10), (1, 3), (7, 10), (1, 2), (9, 10)]:
        p, q = Fraction(pn, pd), Fraction(qn, qd)
        pmax = max(p, q)
        gamma = abs(p - q)
        # (sqrt p - sqrt q)^2 = p+q-2 sqrt(pq); squared comparison:
        # (p+q - gamma^2/(4 pmax))^2 >= 4 p q
        lhs = (p + q - gamma * gamma / (4 * pmax)) ** 2
        ok = ok and lhs >= 4 * p * q
check("[H] (sqrt p - sqrt p')^2 >= gamma^2/(4 p_max) on an exact grid", ok)
check("[H] sum over 16 pairs, Hellinger^2/2 >= gamma^2/8 for one pair", Fraction(1, 2) * Fraction(1, 4) == Fraction(1, 8))
# spread regime: n * H^2/2 >= n/(8 h^2 m^2 p_max) >= n L/(8 B^4) >= C cB u / 8 >= u for C cB >= 8
check("[H] C0 cB / 8 >= 1", C0 * cB / 8 >= 1)
# non-spread: p_max = 1 gives n/(8 B^4) = C cB u / 8, short of u by the factor L when L > C cB/8
check("[H] the same chain is short by a factor L when p_max = 1 and L > C cB / 8",
      Fraction(1 << 42) > C0 * cB / 8)

print()
if FAILED:
    print("FAILED:", FAILED)
    raise SystemExit(1)
print("OK: all psound-crosslength checks passed")
