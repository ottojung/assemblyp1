#!/usr/bin/env python3
"""Exact verifier for the Psi_W+ / letter-collapse note (506 milestone 2).

Standard library and fractions only; exact integer/Fraction arithmetic;
no randomness; no floating point in any decision.
Finite checks are evidence for the stated instances only; the
all-parameter statements are proved in full-read-bl-wplus-506.md.
"""

from fractions import Fraction
from itertools import product
from math import gcd


def primitive(w):
    n = len(w)
    return all(any(w[i] != w[(i + s) % n] for i in range(n)) for s in range(1, n))


def lag_count(X, t, a, b):
    n = len(X)
    return sum(1 for i in range(n) if X[i] == a and X[(i + t) % n] == b)


def lag_prob(X, t, a, b):
    return Fraction(lag_count(X, t, a, b), len(X))


def window_counts(X, L, a):
    n = len(X)
    return [sum(1 for j in range(L) if X[(r + j) % n] == a) for r in range(n)]


def w_block(X, L, alphabet):
    total = Fraction(0)
    for a in alphabet:
        counts = window_counts(X, L, a)
        n = len(counts)
        mean = Fraction(sum(counts), n)
        total += sum((Fraction(c) - mean) ** 2 for c in counts) / n
    return total


def w_triangular(X, L, alphabet):
    total = Fraction(0)
    for a in alphabet:
        e2 = L * lag_prob(X, 0, a, a) + 2 * sum(
            (L - t) * lag_prob(X, t, a, a) for t in range(1, L)
        )
        mean = L * lag_prob(X, 0, a, a)
        total += e2 - mean * mean
    return total


def delta_zero(S, g):
    L = len(g)
    h = len(S)
    g0 = h - L
    for s in range(1, L):
        for a in range(max(max(S), max(g)) + 1):
            for b in range(max(max(S), max(g)) + 1):
                if lag_prob(S, g0 + s, b, a) != lag_prob(g, s, b, a):
                    return False
    return True


def same_lag(S, g):
    L = len(g)
    alpha = max(max(S), max(g)) + 1
    for t in range(1, L):
        for a in range(alpha):
            for b in range(alpha):
                if lag_prob(S, t, a, b) != lag_prob(g, t, a, b):
                    return False
    return True


def check_a():
    # Triangular identity for W_block, exhaustive binary words at N=8, L=5,
    # and listed alphabet-4 words at several (N,L).
    for w in product((0, 1), repeat=8):
        assert w_block(w, 5, (0, 1)) == w_triangular(w, 5, (0, 1))
    samples = [
        ((0, 0, 1, 2, 3, 1, 2, 0, 3, 3, 2, 1), 7),
        ((0, 1, 2, 3, 0, 1, 2, 3, 0, 1), 6),
        ((3, 3, 3, 0, 1, 0, 1, 2, 2, 0, 1), 9),
        ((0, 1, 0, 2), 3),
    ]
    for w, L in samples:
        assert w_block(w, L, (0, 1, 2, 3)) == w_triangular(w, L, (0, 1, 2, 3))
    # Cyclic windows are essential (audit R-W1 / packet): with linear
    # (non-wrapping) starts only, (*) fails on this finite word.
    w_lin = (0, 0, 0, 0, 0, 0, 0, 1)
    linear_counts = [
        sum(1 for j in range(5) if w_lin[r + j] == 1)
        for r in range(len(w_lin) - 5 + 1)
    ]
    assert linear_counts == [0, 0, 0, 1], linear_counts
    e_lin_sq = Fraction(sum(c * c for c in linear_counts), len(linear_counts))
    assert e_lin_sq == Fraction(1, 4), e_lin_sq
    cyclic_rhs = 5 * lag_prob(w_lin, 0, 1, 1) + 2 * sum(
        (5 - t) * lag_prob(w_lin, t, 1, 1) for t in range(1, 5)
    )
    assert cyclic_rhs == Fraction(5, 8), cyclic_rhs
    assert e_lin_sq != cyclic_rhs
    print(f"    NUMERIC-INT linear-window diagnostic: w={w_lin} L=5 a=1 "
          f"linear starts counts={linear_counts} E_lin[count^2]={e_lin_sq} "
          f"!= cyclic-triangular RHS={cyclic_rhs} (exact; cyclic essential)")
    print("[ok] [A] triangular W_block identity (cyclic windows): exhaustive "
          "binary N=8 L=5 and listed alphabet-4 samples; linear-window "
          "diagnostic 1/4 != 5/8 (exact Fractions)")


def check_b():
    # Periodic (non-primitive) all-zero instances: same-lag, W_block=0,
    # constant window counts, S_{i+L}=S_i, period d=gcd(L,h).
    cases = [
        ((0, 1), 3, 5),
        ((0, 1, 2, 3), 2, 3),
        ((0, 0, 1, 2), 3, 5),
        ((0, 1, 1, 2, 3), 2, 3),
    ]
    for B, L1, h1 in cases:
        d = len(B)
        g = B * L1
        S = B * h1
        L = len(g)
        h = len(S)
        assert gcd(L, h) == d and L < h < 2 * L
        assert not primitive(g) and not primitive(S)
        assert delta_zero(S, g) and same_lag(S, g)
        assert w_block(S, L, range(max(B) + 1)) == 0
        for r in range(h):
            assert S[(r + L) % h] == S[r]
            assert S[(r + d) % h] == S[r]
        for a in range(max(B) + 1):
            counts = window_counts(S, L, a)
            assert len(set(counts)) == 1 and counts[0] == sum(1 for x in g if x == a)
        gamma = Fraction(196, 225) * w_block(S, L, range(max(B) + 1))
        assert gamma == 0
    print("[ok] [B] periodic all-zero instances: Delta=0, same-lag, "
          "W_block=0, gamma_Let=0, S period d, non-primitive (exact)")


def check_c():
    # Exhaustive binary primitive same-lag pairs at listed (L,h): none.
    # Finite evidence only; the all-parameter proof is in the note.
    for L, h in ((4, 5), (4, 6), (6, 8), (6, 9), (6, 10)):
        gs = [w for w in product((0, 1), repeat=L) if primitive(w)]
        Ss = [w for w in product((0, 1), repeat=h) if primitive(w)]
        found = 0
        for g in gs:
            for S in Ss:
                if sum(S) * L != sum(g) * h:
                    continue
                if same_lag(S, g):
                    found += 1
        assert found == 0, (L, h, found)
        print(f"    NUMERIC-INT binary primitive same-lag pairs L={L} h={h}: 0 "
              f"(g-words={len(gs)} S-words={len(Ss)}, order-1 equal filtered)")
    print("[ok] [C] exhaustive binary primitive same-lag pairs at listed "
          "(L,h): none (finite evidence only)")


def check_d():
    # Bezout shift illustration: some k with k*L == d (mod h).
    for L, h in ((12, 18), (20, 35), (3035232, 3035328), (30, 42)):
        d = gcd(L, h)
        ks = [k for k in range(h) if (k * L) % h == d]
        assert ks
    # Positive form (repair R-W1b): k is the inverse of L1 mod h1,
    # 1 <= k < h1, and k*L == d (mod h); checked on the samples above
    # and for all 2 <= L < h <= 300 (finite check of the displayed
    # modular-inverse construction, not a substitute for the proof).
    for L, h in ((12, 18), (20, 35), (3035232, 3035328), (30, 42)):
        d = gcd(L, h)
        L1, h1 = L // d, h // d
        k = pow(L1, -1, h1)
        assert 1 <= k < h1 and (k * L) % h == d, (L, h, k)
    for L in range(2, 301):
        for h in range(L + 1, 301):
            d = gcd(L, h)
            L1, h1 = L // d, h // d
            k = pow(L1, -1, h1)
            assert 1 <= k < h1 and (k * L) % h == d, (L, h, k)
    print("[ok] [D] Bezout (positive form): k = inverse of L1 mod h1, "
          "1<=k<h1, k*L=d mod h, on samples and all 2<=L<h<=300 "
          "(shift-by-L invariance implies shift-by-d invariance)")


def check_e():
    # LET ceiling algebra (tiny3 inequality), exact Fractions.
    coeff = Fraction(98, 225) ** 2 * 250 * 10**9 / (253 * 6125)
    assert coeff == Fraction(627200000, 20493), coeff
    thresh = coeff  # (LET) at h=L is L <= thresh
    assert thresh.numerator // thresh.denominator == 30605
    assert Fraction(30605) <= thresh < Fraction(30606)

    def let_holds(L, h):
        return Fraction(98, 225) ** 2 * 250 * 10**9 * h**4 >= 253 * 6125 * L**5

    assert let_holds(30605, 30605)
    assert not let_holds(30606, 30606)
    # Repair R-W4: the unqualified shorthand "uniform only for L<=30605"
    # is refuted for integer h>L by L=30606, h=30607 (and, (LET) being
    # increasing in h, by every integer h with 30606<h<61212).  Via
    # h>=L alone the guarantee stops at L<=30605 (floor(theta)); the
    # exact uniform integer threshold for h>=L+1 is 30609: at h=L+1 the
    # ratio theta*(L+1)^4/L^5 = (theta/L)*(1+1/L)^4 is a product of two
    # decreasing positive factors, hence decreasing in L, and it is
    # >=1 at L=30609 and <1 at L=30610 (exact endpoints checked here).
    assert let_holds(30606, 30607)
    assert let_holds(30606, 61211)
    assert let_holds(30609, 30610)
    assert not let_holds(30610, 30611)
    ratio_30609 = thresh * Fraction(30610, 1) ** 4 / Fraction(30609, 1) ** 5
    ratio_30610 = thresh * Fraction(30611, 1) ** 4 / Fraction(30610, 1) ** 5
    assert ratio_30609 >= 1 and ratio_30610 < 1, (ratio_30609, ratio_30610)
    # Integer-sharp existence edge at maximal h=2L-1 (audit [I]):
    # holds at L=489687, fails at L=489688; the proved sufficient bound
    # L>=489690 below (from the real estimate h<2L) is not sharp.
    assert let_holds(489687, 2 * 489687 - 1)
    assert not let_holds(489688, 2 * 489688 - 1)
    # With h<2L, (LET) is impossible once 16/L < 1/thresh, i.e. L > 16*thresh.
    bound = 16 * thresh
    L0 = bound.numerator // bound.denominator + 1
    assert Fraction(L0 - 1) <= bound < Fraction(L0)
    assert not let_holds(L0, 2 * L0 - 1)
    print(f"    NUMERIC-INT LET coeff thresh(h=L)={thresh} floor=30605; "
          f"integer h>L case L=30606 h=30607 holds; exact uniform integer "
          f"threshold 30609 (holds at 30609,h=30610; fails at 30610,h=30611); "
          f"16*thresh floor={bound.numerator // bound.denominator} L0={L0} "
          f"(exact)")
    print("[ok] [E] LET ceiling: L<=30605 via h>=L alone; exact integer "
          "h>=L+1 uniform threshold 30609 (30606/30607 holds); impossible "
          "for any h<2L beyond 16*thresh (exact Fractions)")


def check_f():
    # Lower-bound algebra used in LET: (196/225)(1/h) > 98/(225L) for h<2L.
    for L, h in ((100, 101), (100, 199), (11857, 20000), (30605, 40000)):
        assert L < h < 2 * L
        assert Fraction(196, 225) * Fraction(1, h) > Fraction(98, 225 * L)
    # gamma=0 collapse on the [B] instances gives Phi_Let^untr = 0.
    B = (0, 1, 2, 3)
    g = B * 3
    S = B * 5
    L = len(g)
    gamma = Fraction(196, 225) * w_block(S, L, (0, 1, 2, 3))
    phi_untr = gamma * gamma / (L * L * (1 + 3 * gamma)) if gamma >= 0 else None
    assert gamma == 0 and phi_untr == 0
    print("[ok] [F] (196/225)(1/h)>98/(225L) for h<2L on samples; "
          "Phi_Let^untr=0 when gamma_Let=0 (exact)")


def check_g():
    # Subscriber / scaling illustration for the letter-mean route:
    # with gamma = K/L (K fixed) and the cap M <= 6125 L/h^4 (h>L),
    # Phi_untr/(kappa*Mcap) is O(1/L^2 * h^4/L^2) -> 0 as L grows at h=L+1.
    # Exact sample values only (the LET ceiling in [E] is the proved bound).
    kappa = Fraction(1, 10**9)
    for L in (200000, 1000000, 5000000):
        h = L + 1
        gamma = Fraction(1, L)  # illustrative Theta(1/L) scale, not a pair
        phi = gamma * gamma / (L * L * (1 + 3 * gamma))
        cap = Fraction(6125 * L, h**4)
        ratio = phi / (kappa * cap)
        assert ratio < 1 and ratio > 0
        print(f"    NUMERIC-INT letter-scale sample L={L} h=L+1 gamma=1/L: "
              f"Phi_untr/(kappa*Mcap)={ratio} <1 (exact Fraction)")
    print("[ok] [G] letter-mean scale: gamma=Theta(1/L) gives "
          "Phi_untr<kappa*Mcap at large sample L (exact samples)")


def main():
    check_a()
    check_b()
    check_c()
    check_d()
    check_e()
    check_f()
    check_g()
    print("OK: all wplus checks passed")


if __name__ == "__main__":
    raise SystemExit(main())
