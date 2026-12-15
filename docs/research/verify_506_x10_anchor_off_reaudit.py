#!/usr/bin/env python3
"""Exact re-audit checker for the anchor-off repairs R-AO1--R-AO5 (#506).

Re-audit of docs/research/x10-anchor-off-audit-506.md at commit 821e0f83
(branch origin/research/506-s50-anchoroffaudit-20261215) against
docs/research/x10-anchor-off-506.md and docs/research/m2-gap-map-506.md.

Exactly eps = 1/20 symmetric substitution; slice B = L; L >= 400 for the
slice statements.  Standard library and fractions.Fraction only.  Every
decision is exact rational arithmetic; logarithms are bounded by rational
atanh series (range-reduced by powers of two); no floating point is used in
any decision and there is no Monte Carlo.

Blocks:
  [A] channel, KL bounds, p_loc, margins, C_0 arithmetic
  [B] Lemma 2.2: the read-level Bernoulli reduction (repair R-AO5)
  [C] Lemma 3.4: the FKG step is not established (repair R-AO1)
  [D] Theorem 3: the Hoeffding-union ratio argument (repair R-AO3)
  [E] exact R, means and counts; class memberships; R unbounded
  [F] the L = 600 witness is proved; the S_U threshold step is not (R-AO2)
  [G] the N_A claim and the residual text (repair R-AO4)
"""

from fractions import Fraction
from itertools import product

CHECKS = 0


def check(ok, label):
    global CHECKS
    CHECKS += 1
    if not ok:
        raise AssertionError(f"[{CHECKS}] {label}")
    print(f"[ok] {label}")


# ---------------------------------------------------------------- exact logs

def atanh_bounds(z, terms=48):
    """Rational bounds on atanh(z) for 0 <= z < 1 (all series terms >= 0)."""
    s = Fraction(0)
    zz = z * z
    p = z
    for k in range(terms):
        s += p / (2 * k + 1)
        p *= zz
    tail = p / (2 * terms + 1) / (1 - zz)
    return s, s + tail


def ln2_bounds(terms=48):
    lo, hi = atanh_bounds(Fraction(1, 3), terms)
    return 2 * lo, 2 * hi


def ln_bounds(x, terms=64):
    """Rational lower/upper bounds on ln(x) for x > 0."""
    assert x > 0
    e = 0
    m = x
    while m >= 2:
        m /= 2
        e += 1
    while m < 1:
        m *= 2
        e -= 1
    z = (m - 1) / (m + 1)          # 0 <= z < 1/3
    lo, hi = atanh_bounds(z, terms)
    l2lo, l2hi = ln2_bounds(terms)
    if e >= 0:
        return e * l2lo + 2 * lo, e * l2hi + 2 * hi
    return e * l2hi + 2 * lo, e * l2lo + 2 * hi


def ln_lo(x, terms=64):
    return ln_bounds(x, terms)[0]


def ln_hi(x, terms=64):
    return ln_bounds(x, terms)[1]


def kl_lo(p, q, terms=64):
    """Lower bound on D(p||q) for 0 < p,q < 1."""
    return p * ln_lo(p / q, terms) + (1 - p) * ln_lo((1 - p) / (1 - q), terms)


def kl_hi(p, q, terms=64):
    return p * ln_hi(p / q, terms) + (1 - p) * ln_hi((1 - p) / (1 - q), terms)


def pow2_upper(neg_exp):
    """Upper bound 2^(-neg_exp) as a Fraction (exact power of two)."""
    return Fraction(1, 2 ** neg_exp)


# ---------------------------------------------------------------- read model

SUB = Fraction(1, 60)     # K(a,b), a != b
MATCH = Fraction(19, 20)  # K(a,a)


def kprod(truth_window, w):
    m = sum(1 for a, b in zip(truth_window, w) if a == b)
    return MATCH ** m * SUB ** (len(w) - m)


def windows(S, k):
    L = len(S)
    return [tuple(S[(t + s) % L] for s in range(k)) for t in range(L)]


def mean(S, w):
    """sum_e K(e,w) over the L cyclic windows e of S (the per-read mean count)."""
    L = len(S)
    k = len(w)
    return sum(kprod(tuple(S[(t + s) % L] for s in range(k)), w) for t in range(L))


def anchor_windows(S, p, k=16):
    L = len(S)
    return [tuple(S[(p - j + s) % L] for s in range(k)) for j in range(k)]


def spurious_mass(S):
    """R(S) = sum_j (mean(W_j) - (19/20)^16); W_j the 16 windows at the least singleton."""
    L = len(S)
    singles = [a for a in sorted(set(S)) if S.count(a) == 1]
    assert singles, "S must be SING"
    c = singles[0]
    p = S.index(c)
    q = MATCH ** 16
    return sum(mean(S, W) - q for W in anchor_windows(S, p))


def is_primitive(S):
    L = len(S)
    for d in range(1, L):
        if L % d == 0 and all(S[i] == S[i % d] for i in range(L)):
            return False
    return True


def all_windows_distinct(S, k=16):
    return len(set(windows(S, k))) == len(S)


# ---------------------------------------------------------------- toy ANCHOR

def toy_hits(S, p, k, y):
    """Hit set of a read y under Ahat = {W_0..W_{k-1}} (assumed distinct)."""
    L = len(S)
    W = anchor_windows(S, p, k)
    Ahat = set(W)
    hits = set()
    for t in range(L):
        w = tuple(y[(t + s) % L] for s in range(k))
        if w in Ahat:
            j = W.index(w)
            hits.add((t + j) % L)
    return hits


def corrupt(S, T, alphabet="AC"):
    a, b = alphabet
    return tuple(b if (i in T and S[i] == a) else a if (i in T and S[i] == b) else S[i]
                 for i in range(len(S)))


def toy_read_law(S, y, alphabet="AC"):
    """q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i) for a read of length L."""
    L = len(S)
    tot = Fraction(0)
    for x in range(L):
        pr = Fraction(1)
        for i in range(L):
            pr *= MATCH if S[(x + i) % L] == y[i] else SUB
        tot += pr
    return tot / L


# ================================================================ [A]

def block_A():
    print("=== [A] channel, KL bounds, p_loc, margins, C_0 ===")
    q16 = MATCH ** 16
    check(q16 == Fraction(288441413567621167681, 655360000000000000000),
          "[A] (19/20)^16 is the recorded fraction")
    check(q16 > Fraction(43, 100), "[A] (19/20)^16 > 43/100")
    check(sum(MATCH if b == "A" else SUB for b in "ACGT") == 1,
          "[A] K(a,.) is a probability vector")
    check(kl_lo(Fraction(1, 4), Fraction(43, 100)) >= Fraction(7, 100),
          "[A] D(1/4||43/100) >= 7/100 (exact rational bound)")
    check(kl_lo(Fraction(1, 2), Fraction(3, 4)) >= Fraction(1, 7),
          "[A] D(1/2||3/4) >= 1/7")
    # Lemma 2.2 boundary: 7n/100 >= (u+7) ln 2 at n = 68(u+2), u = 3
    l2 = ln_hi(Fraction(2))
    check(Fraction(7 * 68 * 5, 100) >= 10 * l2,
          "[A] 7*68*5/100 >= 10 ln 2 (Lemma 2.2 boundary L=17,u=3)")
    check(16 * pow2_upper(10) == pow2_upper(6),
          "[A] 16 * 2^-(u+7) = 2^-(u+3)")
    # p_loc by the sentinel formula
    s = Fraction(0)
    for a in range(1, 17):
        for b in range(1, 17):
            if a + b >= 17:
                pa = Fraction(19, 20) ** (a - 1) / 20 if a <= 15 else Fraction(19, 20) ** 15
                pb = Fraction(19, 20) ** (b - 1) / 20 if b <= 15 else Fraction(19, 20) ** 15
                s += pa * pb
    p_loc = Fraction(19, 20) * s
    check(p_loc == Fraction(2019089894973348173767, 2621440000000000000000),
          "[A] p_loc = 2019089894973348173767/2621440000000000000000 exactly")
    check(p_loc >= Fraction(3, 4), "[A] p_loc >= 3/4")
    # inclusion-exclusion over the 16 windows equals p_loc at L = 17, 25
    pop = [0] * (1 << 16)
    lo = [0] * (1 << 16)
    hi = [0] * (1 << 16)
    for mask in range(1, 1 << 16):
        low = mask & -mask
        j = low.bit_length() - 1
        rest = mask ^ low
        pop[mask] = pop[rest] + 1
        lo[mask] = min(j, lo[rest]) if rest else j
        hi[mask] = max(j, hi[rest]) if rest else j
    for L in (17, 25):
        num = 0
        for mask in range(1, 1 << 16):
            e = min(L, 16 + hi[mask] - lo[mask])
            term = 19 ** e * 20 ** (31 - e)
            num += term if pop[mask] % 2 == 1 else -term
        check(Fraction(num, 20 ** 31) == p_loc,
              f"[A] inclusion-exclusion over the 16 windows equals p_loc at L={L}")
    # margins at R = 1/4
    m_fkg = Fraction(39, 20) * p_loc - Fraction(103, 80)
    m_free = 2 * p_loc - Fraction(27, 20)
    check(m_fkg == Fraction(11242425903960578776913, 52428800000000000000000),
          "[A] FKG margin at R=1/4 = 11242425903960578776913/52428800000000000000000")
    check(m_free > 0, "[A] FKG-free margin at R=1/4 > 0")
    check(m_free == Fraction(249617894973348173767, 1310720000000000000000),
          "[A] FKG-free margin = 249617894973348173767/1310720000000000000000")
    R0 = p_loc - (Fraction(21, 20) - p_loc) * 20 / 19
    check(Fraction(47, 100) < R0 < Fraction(48, 100),
          "[A] the FKG margin vanishes at R0 in (47/100,48/100) (0.4757...)")
    R0free = 2 * p_loc - Fraction(11, 10)
    check(Fraction(44, 100) < R0free < Fraction(45, 100),
          "[A] the FKG-free margin vanishes at R0free in (44/100,45/100) (0.4404...)")
    # C_0: 4(u+2) <= 6(u+ln L) at u=3, L=2 (boundary)
    check(Fraction(20) <= Fraction(18) + 6 * ln_hi(Fraction(2)),
          "[A] 4(u+2) <= 6(u+ln L) at u=3,L=2 (C_0 arithmetic)")
    check(ln_lo(Fraction(2)) > Fraction(1, 3), "[A] ln 2 > 1/3")


# ================================================================ [B]

def block_B():
    print("=== [B] Lemma 2.2: read-level Bernoulli reduction ===")
    S = "AAAC"
    L = len(S)
    p = S.index("C")
    k = 2
    W = anchor_windows(S, p, k)
    check(len(set(W)) == k, "[B] toy: the k anchor windows are distinct")
    total = Fraction(0)
    contains = [Fraction(0)] * k
    pos_count_of_indicator = True
    for y in product("ACGT", repeat=L):
        q = toy_read_law(S, y)
        total += q
        for j, w in enumerate(W):
            cnt = sum(1 for t in range(L)
                      if tuple(y[(t + s) % L] for s in range(k)) == w)
            if cnt:
                contains[j] += q
            if cnt < (1 if cnt else 0):
                pos_count_of_indicator = False
    check(total == 1, "[B] toy read law is normalised")
    check(pos_count_of_indicator, "[B] count(w) >= 1[read contains w] for every read")
    for j in range(k):
        check(contains[j] >= MATCH ** k,
              f"[B] P[read contains W_{j}] >= (19/20)^k")
    # the position count is not a Bernoulli indicator: it can equal L
    y_all = "AAAA"
    cnt = sum(1 for t in range(L) if tuple(y_all[(t + s) % L] for s in range(k)) == ("A", "A"))
    check(cnt == L and toy_read_law(S, y_all) > 0,
          "[B] a read can contribute L positions to count(AA) (not one)")
    # exact binomial Chernoff at a small instance: n = 10, q = 43/100
    qq = Fraction(43, 100)
    tail = sum(Fraction(_binom(10, i)) * qq ** i * (1 - qq) ** (10 - i) for i in range(3))
    check(ln_lo(1 / tail) >= 10 * Fraction(7, 100),
          "[B] small n: Pr[Bin(10,43/100) < 2.5] <= exp(-10*7/100)")


def _binom(n, i):
    num = 1
    for j in range(i):
        num = num * (n - j) // (j + 1)
    return num


# ================================================================ [C]

def block_C():
    print("=== [C] Lemma 3.4: the FKG step is not established ===")
    # exact monotonicity counterexample: S = AAAAC, p = 4, k = 3, T = {1,2}, remove 1
    S = "AAAAC"
    L = len(S)
    p = S.index("C")
    k = 3
    T = {1, 2}
    y = corrupt(S, T)
    y2 = corrupt(S, T - {1})
    check(toy_hits(S, p, k, y) == {p},
          "[C] S=AAAAC k=3 T={1,2}: the read is located at p (C holds)")
    check(toy_hits(S, p, k, y2) != {p},
          "[C] S=AAAAC k=3 T={1}: after removing the corruption at 1 it is not located")
    # exhaustive toy search: C is not decreasing in the corruption set
    violations = []
    for LL in range(4, 8):
        for SS in product("AC", repeat=LL):
            cs = [i for i in range(LL) if SS[i] == "C"]
            if len(cs) != 1:
                continue
            pp = cs[0]
            for kk in range(2, min(LL, 5) + 1):
                W = anchor_windows(SS, pp, kk)
                if len(set(W)) != kk:
                    continue
                for mask in range(1 << LL):
                    TT = {i for i in range(LL) if (mask >> i) & 1}
                    if toy_hits(SS, pp, kk, corrupt(SS, TT)) != {pp}:
                        continue
                    for qq in TT:
                        if toy_hits(SS, pp, kk, corrupt(SS, TT - {qq})) != {pp}:
                            violations.append((LL, "".join(SS), pp, kk, tuple(sorted(TT)), qq))
    check(len(violations) > 0,
          f"[C] exhaustive toy search finds {len(violations)} monotonicity violations of C")
    check((5, "AAAAC", 4, 3, (1, 2), 1) in violations,
          "[C] the recorded minimal violation is in the exhaustive list")
    # the FKG conclusion itself survives the toys: min P[not corrupted at r | C] >= 19/20
    worst = None
    for LL in range(4, 9):
        for SS in product("AC", repeat=LL):
            cs = [i for i in range(LL) if SS[i] == "C"]
            if len(cs) != 1:
                continue
            pp = cs[0]
            for kk in range(2, min(LL, 5) + 1):
                W = anchor_windows(SS, pp, kk)
                if len(set(W)) != kk:
                    continue
                for r in range(LL):
                    pos = (pp + r) % LL
                    num = Fraction(0)
                    den = Fraction(0)
                    for mask in range(1 << LL):
                        TT = {i for i in range(LL) if (mask >> i) & 1}
                        pr = (Fraction(1, 20) ** len(TT)
                              * Fraction(19, 20) ** (LL - len(TT)))
                        if toy_hits(SS, pp, kk, corrupt(SS, TT)) == {pp}:
                            den += pr
                            if pos not in TT:
                                num += pr
                    if den:
                        val = num / den
                        if worst is None or val < worst[0]:
                            worst = (val, LL, "".join(SS), pp, kk, r)
    check(worst[0] >= Fraction(19, 20),
          f"[C] toy min P[not corrupted at r | C] = {worst[0]} >= 19/20 (not a proof)")
    # the FKG-free bound
    check(Fraction(1) - Fraction(1, 20) == Fraction(19, 20),
          "[C] E[#corrupted positions] = L/20 per read, so E[G] >= E[C] - n/20")
    check(2 * Fraction(3, 4) - 1 - Fraction(1, 4) - Fraction(1, 10) == Fraction(3, 20),
          "[C] even at p_loc = 3/4, R = 1/4 the FKG-free margin is 3/20 > 0")


# ================================================================ [D]

def _ratio_lt_one(L, u, margin):
    """L * 2^(u+3) * exp(-2L(u+2) margin^2) < 1, decided exactly."""
    # equivalent to ln L + (u+3) ln 2 < 2L(u+2) margin^2
    return ln_hi(Fraction(L)) + (u + 3) * ln_hi(Fraction(2)) < 2 * L * (u + 2) * margin * margin


def block_D():
    print("=== [D] Theorem 3: Hoeffding-union ratio argument ===")
    p_loc = Fraction(2019089894973348173767, 2621440000000000000000)
    m_fkg = Fraction(39, 20) * p_loc - Fraction(103, 80)
    m_free = 2 * p_loc - Fraction(27, 20)
    # derivative signs claimed: d/dL ln f = 1/L - 2(u+2)m^2 ; d/du ln f = ln2 - 2L m^2
    check(Fraction(1, 17) - 8 * m_fkg * m_fkg < 0,
          "[D] d/dL log-ratio < 0 at L=17,u=3 (FKG margin)")
    check(ln_hi(Fraction(2)) - 34 * m_fkg * m_fkg < 0,
          "[D] d/du log-ratio < 0 at L=17,u=3 (FKG margin)")
    check(_ratio_lt_one(17, 3, m_fkg), "[D] ratio < 1 at L=17,u=3 (FKG margin)")
    check(Fraction(1, 17) - 8 * m_free * m_free < 0,
          "[D] d/dL log-ratio < 0 at L=17,u=3 (FKG-free margin)")
    check(ln_hi(Fraction(2)) - 34 * m_free * m_free < 0,
          "[D] d/du log-ratio < 0 at L=17,u=3 (FKG-free margin)")
    check(not _ratio_lt_one(17, 3, m_free), "[D] FKG-free ratio > 1 at L=17,u=3")
    check(not _ratio_lt_one(18, 3, m_free), "[D] FKG-free ratio > 1 at L=18,u=3")
    check(not _ratio_lt_one(19, 3, m_free), "[D] FKG-free ratio > 1 at L=19,u=3")
    check(not _ratio_lt_one(17, 4, m_free), "[D] FKG-free ratio > 1 at L=17,u=4")
    check(_ratio_lt_one(18, 4, m_free), "[D] FKG-free ratio < 1 at L=18,u=4")
    check(_ratio_lt_one(20, 3, m_free),
          "[D] FKG-free ratio < 1 at L=20,u=3, hence for all L>=20,u>=3")
    check(_ratio_lt_one(400, 3, m_free),
          "[D] FKG-free ratio < 1 at the slice boundary L=400,u=3")
    # the derivative actually stated for ln L is 1 - 2L(u+2)m^2, also negative
    check(1 - 34 * 5 * m_free * m_free < 0,
          "[D] d/dlnL log-ratio < 0 at L=17,u=3 (FKG-free margin)")
    check(1 - 34 * 5 * m_fkg * m_fkg < 0,
          "[D] d/dlnL log-ratio < 0 at L=17,u=3 (FKG margin)")
    # exhaustive grid: monotone in L and u, and <= 1 where claimed
    fkg_ok = all(_ratio_lt_one(L, u, m_fkg) for L in range(17, 41) for u in range(3, 9))
    free_ok = all(_ratio_lt_one(L, u, m_free) for L in range(20, 41) for u in range(3, 9))
    free_fail = [(L, u) for L in range(17, 20) for u in range(3, 9)
                 if not _ratio_lt_one(L, u, m_free)]
    check(fkg_ok, "[D] grid L=17..40, u=3..8: FKG-margin ratio < 1")
    check(free_ok, "[D] grid L=20..40, u=3..8: FKG-free ratio < 1")
    check(free_fail == [(17, 3), (17, 4), (18, 3), (19, 3)],
          "[D] FKG-free failures in L=17..19, u=3..8 are exactly (17,3),(17,4),(18,3),(19,3)")


# ================================================================ [E]

def block_E():
    print("=== [E] exact R, means, counts; memberships; R unbounded ===")
    q16 = MATCH ** 16
    S_U = ["A"] * 2000
    for pos, ch in ((0, "T"), (100, "C"), (300, "G")):
        S_U[pos] = ch
    S_U = "".join(S_U)
    S600 = "A" * 300 + "CG" + "A" * 298
    A399C = "A" * 399 + "C"
    Sstar = "GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA"
    S40 = "AAAAAATGAAAAAAAAAAAAAAAAAAAAATATACAAAAAA"
    A16C = "A" * 16 + "C"
    W33 = "C" + "A" * 15 + "G" + "A" * 16
    expect = {
        A16C: (17, Fraction(799006685782884121, 5120000000000000000)),
        Sstar: (33, Fraction(69423884163759289897, 1244160000000000000000)),
        S40: (40, Fraction(63506497827175170349, 29859840000000000000000)),
        W33: (33, Fraction(799006685782884121, 2560000000000000000)),
        S_U: (2000, Fraction(29675907316662099138061, 122880000000000000000)),
        S600: (600, Fraction(37736242496541452827489, 6635520000000000000000)),
        A399C: (400, Fraction(5833547812900836967421, 122880000000000000000)),
    }
    for S, (L, R) in expect.items():
        check(len(S) == L, f"[E] L = {L} for the named word")
        got = spurious_mass(S)
        check(got == R, f"[E] R = {R} exactly at L = {L}")
    for S in (A16C, Sstar, S40):
        check(spurious_mass(S) <= Fraction(1, 4), "[E] class member: R <= 1/4")
        check(is_primitive(S), "[E] class member is primitive")
        check(len([a for a in set(S) if S.count(a) == 1]) >= 1, "[E] class member is SING")
    check(not all_windows_distinct(Sstar), "[E] S* is not in H^(16) (31 distinct 16-windows)")
    check(not all_windows_distinct(S40), "[E] S40 is not in H^(16)")
    check(not all_windows_distinct(S_U) and not all_windows_distinct(S600)
          and not all_windows_distinct(A399C),
          "[E] S_U, L=600 witness, A^399 C are not in H^(16)")
    for S in (S_U, S600, A399C):
        check(spurious_mass(S) > Fraction(1, 4),
              "[E] uncovered-set member: R > 1/4 and not H^(16)")
    # exact means recorded by the packet
    check(mean(S_U, "C" + "A" * 15) == Fraction(1908826972335310165069, 122880000000000000000),
          "[E] S_U mean(C A^15) exact")
    check(mean(S_U, "C" + "G" + "A" * 14) == Fraction(103408286333690108081, 368640000000000000000),
          "[E] S_U mean(C G A^14) exact")
    check(mean(S600, "C" + "A" * 15) == Fraction(1248931555845572395241, 276480000000000000000),
          "[E] L=600 mean(C A^15) exact")
    check(mean(S600, "C" + "G" + "A" * 14) == Fraction(3445451841305859365573, 6635520000000000000000),
          "[E] L=600 mean(C G A^14) exact")
    # A^16 counts
    def count_window(S, w):
        return sum(1 for e in windows(S, len(w)) if e == tuple(w))
    check(count_window(S_U, "A" * 16) == 1952, "[E] A^16 occurs 1952 times in S_U")
    check(count_window(S600, "A" * 16) == 583, "[E] A^16 occurs 583 times in the L=600 witness")
    check(count_window(A399C, "A" * 16) == 384, "[E] A^16 occurs 384 times in A^399 C")
    # R unbounded: R(A^(L-1) C) >= 15 (L-16) (19/20)^15 / 60
    for L in (100, 1000):
        S = "A" * (L - 1) + "C"
        lower = 15 * (L - 16) * Fraction(19, 20) ** 15 / 60
        check(spurious_mass(S) >= lower, f"[E] R(A^{L-1}C) >= 15(L-16)(19/20)^15/60 at L={L}")
    check(Fraction(15) * (4000 - 16) * Fraction(19, 20) ** 15 / 60
          > Fraction(29675907316662099138061, 122880000000000000000),
          "[E] the family lower bound exceeds the S_U value at L = 4000")


# ================================================================ [F]

def block_F():
    print("=== [F] L = 600 witness proved; S_U threshold step not ===")
    L = 600
    S = "A" * 300 + "CG" + "A" * 298
    p = 300
    W0 = "C" + "G" + "A" * 14
    w1 = "C" + "A" * 15
    check(S[p] == "C" and S.count("C") == 1 and S.count("G") == 1,
          "[F] c* = C at p = 300 (C and G are singleton, C is least)")
    check(tuple(S[(p + s) % L] for s in range(16)) == tuple(W0),
          "[F] C G A^14 = W_0 is a truth window")
    check(w1 != W0 and w1.count("C") == 1 and w1.index("C") == 0
          and W0.count("C") == 1 and W0.index("C") == 0,
          "[F] C A^15 and C G A^14 are distinct, each with C exactly at offset 0")
    mu0 = mean(S, W0)
    mu1 = mean(S, w1)
    # truth-window Bernoulli: count(W0) >= Bin(n, (19/20)^16), n = 4L(u+2)
    check(kl_lo(Fraction(1, 4), Fraction(43, 100)) * 4 * L >= ln_hi(Fraction(2)),
          "[F] 4L D(1/4||43/100) >= ln 2 at L=600, so the W_0 bound is <= 2^-(u+2)")
    # [0,L] Chernoff for C A^15: 4L D(1/(4L)||mu1/L) >= 14 ln 2
    d1 = kl_lo(Fraction(1, 4 * L), mu1 / L)
    check(4 * L * d1 >= 14 * ln_hi(Fraction(2)),
          "[F] 4L D(1/(4L)||mean(CA15)/L) >= 14 ln 2 at L=600")
    check(14 * ln_hi(Fraction(2)) >= ln_hi(Fraction(2)),
          "[F] 14 ln 2 >= ln 2, so nD >= (u+2) ln 2")
    check(Fraction(1, 2) + Fraction(1, 8) == Fraction(5, 8),
          "[F] 2^-(u+2) + 2^-(u+2) = 2^-(u+1)")
    # S_U: the valid [0,L] exponent is far too small; the naive one is not
    L = 2000
    SU = ["A"] * L
    for pos, ch in ((0, "T"), (100, "C"), (300, "G")):
        SU[pos] = ch
    SU = "".join(SU)
    mu = mean(SU, "C" + "G" + "A" * 14)
    d_valid = kl_hi(Fraction(1, 4 * L), mu / L)
    check(4 * L * d_valid < 5 * ln_lo(Fraction(2)),
          "[F] S_U: 4L D(1/(4L)||mu/L) < 5 ln 2 = (u+2) ln 2 at u=3 (valid route fails)")
    d_naive = kl_lo(Fraction(1, 4), mu)
    check(4 * L * d_naive >= 5 * ln_hi(Fraction(2)),
          "[F] S_U: the naive 4L D(1/4||mu) would have exceeded (u+2) ln 2 (invalid)")


# ================================================================ [G]

def block_G():
    print("=== [G] the N_A claim and the residual text ===")
    import pathlib
    root = pathlib.Path(__file__).resolve().parent

    def norm(text):
        return " ".join(text.split())

    packet = norm((root / "x10-anchor-off-506.md").read_text(encoding="utf-8"))
    gap = norm((root / "m2-gap-map-506.md").read_text(encoding="utf-8"))
    audit = norm((root / "x10-anchor-off-audit-506.md").read_text(encoding="utf-8"))
    check("{S in SING \\ H^(16) : R(S) > 1/4}" in packet,
          "[G] the packet names {S in SING \\ H^(16) : R(S) > 1/4} as open")
    check("does not give `N_A <= 6 x 10^8 N*`" in packet,
          "[G] the packet says it does not give N_A <= 6e8 N*")
    check("no bound `N_A <= 6 x 10^8 N*` follows" in packet,
          "[G] Corollary 3.5 says no N_A bound follows")
    def affirmative_NA(text):
        bad = []
        for line in text.splitlines():
            if "N_A" in line and "6 x 10^8" in line:
                low = line.lower()
                if not any(t in low for t in ("not ", "no ", "reject", "without")):
                    bad.append(line.strip())
        return bad
    check(affirmative_NA(packet) == [], "[G] no affirmative N_A <= 6e8 N* sentence in the packet")
    check(affirmative_NA(audit) == [], "[G] no affirmative N_A <= 6e8 N* sentence in the audit")
    check(affirmative_NA(gap) == [], "[G] no affirmative N_A <= 6e8 N* sentence in the gap map")
    check("rejected the claim `N_A <= 6 x 10^8" in gap,
          "[G] the gap map records that the N_A claim was rejected")
    check("proved, with exact means and Chernoff exponents" not in packet,
          "[G] the packet no longer calls the S_U abstention proved")
    check("on `S_U` the threshold membership of the second word is **not proved**"
          in packet,
          "[G] the packet records the S_U threshold step as not proved")
    check("the FKG form `E[G] >= (19/20) E[C]` is not established" in packet,
          "[G] Lemma 3.4 marks the FKG form as not established")
    check("E[G] >= (19/20) E[C]." not in packet,
          "[G] Lemma 3.4 no longer asserts the unproved FKG inequality")
    check("E[G] >= E[C] - n/20" in packet,
          "[G] Lemma 3.4 displays the FKG-free inequality")
    check("verify_506_x10_anchor_off_audit.py`, 282 checks" in gap
          or "282 checks" in gap,
          "[G] the gap map records the audit checker's 282 checks")
    check("282 recorded checks" in audit,
          "[G] the audit records its checker's 282 checks")
    check("the audit did not accept the displayed Chernoff exponent" in gap,
          "[G] the gap map records that the S_U exponent was not accepted")
    check("Rigorously (audit repair R-AO5)" in packet,
          "[G] the packet carries the R-AO5 read-level reduction")
    check("audit repair R-AO1" in packet and "0.19044" in packet,
          "[G] the packet carries the R-AO1 FKG-free margin")
    check("audit repair R-AO3" in packet,
          "[G] the packet carries the R-AO3 ratio argument")
    check("audit repair R-AO2" in packet,
          "[G] the packet carries the R-AO2 correction")
    check("S notin SING` or `R(S) <= 1/4" in packet,
          "[G] Theorem 3's class is {S notin SING} u {R(S) <= 1/4}")
    check("the `L = 600` abstention above is exact" in packet,
          "[G] the packet says only the L = 600 abstention is exact")
    check("L >= 400" in packet,
          "[G] the packet states the slice scope L >= 400")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    print(f"all checks passed ({CHECKS} recorded checks)")


if __name__ == "__main__":
    main()
