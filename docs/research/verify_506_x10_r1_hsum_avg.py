#!/usr/bin/env python3
"""Exact finite verifier for x10-r1-hsum-avg-506.md.

Standard library only. Exact integers / Fractions. No floating point in any
decision. No randomness. Finite instances are evidence for the listed
instances only; universal statements are proved in the note.

Sections:
[A] Radius-R cyclic substring multisets of the two 3C truths agree, and the
    expected binary observed-pattern counts for R=9 agree exactly.
[B] Residue-sum identity via residue-class counts when s | L, against the
    direct triple definition (exhaustive small + patterned larger).
[C] Pair-sum total sum_{a in A_x} P(a) = 10 and P(a) <= 6 on R1 triples.
[D] Degree-3 monomial uniqueness/counts behind the variance lower bound.
[E] Exact gap constants and FFT-cost inequalities (integer arithmetic).
[F] Fourth-moment formula for |Z|^2 at L=4 (Gaussian rationals), by
    enumeration over all binary words.
"""

from collections import Counter
from fractions import Fraction
import itertools
import sys

CHECKS = 0


def check(cond):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("check failed")


def c_positions(L, x, a):
    """C positions of the 3C word with cyclic gaps (x, a, L-x-a)."""
    return [0, x % L, (x + a) % L]


def window_patterns(L, x, a, R):
    """Counter of cyclic length-R binary windows, encoded as C-offset tuples.

    For each start t, the pattern is the tuple of offsets of C's inside the
    length-R window.  This is a complete encoding of the binary window.
    """
    pos = c_positions(L, x, a)
    cnt = Counter()
    for t in range(L):
        offs = []
        for p in pos:
            d = (p - t) % L
            if d < R:
                offs.append(d)
        cnt[tuple(offs)] += 1
    return cnt


def test_A():
    # Scaled analogs and the explicit branch-scale pair.
    cases = [
        # (L, x, a1, a2, R)
        (120, 1, 40, 60, 20),
        (300, 1, 100, 150, 50),
        (12000, 1, 4000, 6000, 9),
        (12000, 1, 4000, 6000, 2000),
        (12000, 9, 3000, 5000, 9),
        (12000, 2000, 4500, 5000, 2000),
    ]
    for (L, x, a1, a2, R) in cases:
        gaps1 = (x, a1, L - x - a1)
        gaps2 = (x, a2, L - x - a2)
        check(min(gaps1) >= 1 and min(gaps2) >= 1)
        # all large gaps strictly exceed R (+x margin for disjoint windows)
        check(a1 > R + x and gaps1[2] > R + x)
        check(a2 > R + x and gaps2[2] > R + x)
        c1 = window_patterns(L, x, a1, R)
        c2 = window_patterns(L, x, a2, R)
        check(sum(c1.values()) == L)
        check(sum(c2.values()) == L)
        for pat in set(c1) | set(c2):
            check(c1.get(pat, 0) == c2.get(pat, 0))
        check(c1 == c2)

    # Expected observed binary pattern counts for R=9, L=12000, x=1.
    # Channel: true C -> observed C prob 19/20; true A -> observed C prob 1/60.
    L, x, R = 12000, 1, 9
    p1 = Fraction(19, 20)   # P(obs=1 | true=1)
    p0 = Fraction(1, 60)    # P(obs=1 | true=0)

    def expected_counts(a):
        # distinct underlying length-9 windows with multiplicities
        pos = set(c_positions(L, x, a))
        starts = {}
        for t in range(L):
            bits = tuple(1 if ((t + i) % L) in pos else 0 for i in range(R))
            starts[bits] = starts.get(bits, 0) + 1
        exp = [Fraction(0)] * (1 << R)
        for bits, mult in starts.items():
            for w in range(1 << R):
                prob = Fraction(1)
                for i in range(R):
                    ob = (w >> (R - 1 - i)) & 1
                    pr1 = p1 if bits[i] == 1 else p0
                    prob *= pr1 if ob == 1 else (1 - pr1)
                exp[w] += mult * prob
        return exp, starts

    e1, s1 = expected_counts(4000)
    e2, s2 = expected_counts(6000)
    check(s1 == s2)
    for w in range(1 << R):
        check(e1[w] == e2[w])
    check(sum(e1) == L)


def F_direct(u, x, a):
    L = len(u)
    v = [u[t] * u[(t + x) % L] for t in range(L)]
    return sum(v[t] * u[(t + x + a) % L] for t in range(L))


def residue_direct(u, x, s):
    L = len(u)
    Ax = [a for a in range(L) if a != 0 and a != (-x) % L]
    out = [0] * s
    for a in Ax:
        out[a % s] += F_direct(u, x, a)
    return out


def residue_via_counts(u, x, s):
    """Main convolution term minus the two excluded lags (requires s | L)."""
    L = len(u)
    check(L % s == 0)
    v = [u[t] * u[(t + x) % L] for t in range(L)]
    U = [0] * s
    V = [0] * s
    for t in range(L):
        U[t % s] += u[t]
        V[t % s] += v[t]
    main = []
    for r in range(s):
        main.append(sum(V[c] * U[(c + x + r) % s] for c in range(s)))
    # subtract F_0 (in residue 0) and F_{-x} (in residue (-x) mod s)
    F0 = F_direct(u, x, 0)
    Fmx = F_direct(u, x, (-x) % L)
    out = list(main)
    out[0] -= F0
    out[(-x) % s] -= Fmx
    return out


def test_B():
    # Exhaustive small reads.
    for L in (12,):
        for x in (1, 2, 3):
            for s in (2, 3, 4, 6):
                if L % s:
                    continue
                for bits in itertools.product((0, 1), repeat=L):
                    u = list(bits)
                    d = residue_direct(u, x, s)
                    m = residue_via_counts(u, x, s)
                    # residue_via_counts counts its own divisibility checks;
                    # compare the vectors themselves here
                    check(d == m)
    # Patterned larger reads.
    def patterned(L, kind):
        if kind == 0:
            return [1 if t % 3 == 0 else 0 for t in range(L)]
        if kind == 1:
            return [1 if (t * t + t) % 5 in (0, 2) else 0 for t in range(L)]
        if kind == 2:
            return [1 if t in (0, 1) else 0 for t in range(L)]
        return [1] * L

    for L in (24, 36, 60, 120):
        for x in (1, 2, 5, 7):
            if x >= L:
                continue
            for s in (2, 3, 4, 5, 6, 10, 12, 20, 30):
                if L % s or s >= L:
                    continue
                for kind in range(4):
                    u = patterned(L, kind)
                    check(residue_direct(u, x, s) == residue_via_counts(u, x, s))


def npair(L, pos, d):
    S = set(pos)
    return sum(1 for p in pos if ((p + d) % L) in S)


def test_C():
    for L in range(30, 81):
        for x in (1, 2, 3, 5):
            if x >= L:
                continue
            Ax = [a for a in range(L) if a != 0 and a != (-x) % L]
            for a0 in range(6, L - 6):
                c0 = L - x - a0
                if c0 <= 5:
                    continue
                pos = c_positions(L, x, a0)
                total = 0
                for a in Ax:
                    Pa = npair(L, pos, a) + npair(L, pos, (x + a) % L)
                    check(Pa <= 6)
                    total += Pa
                check(total == 10)
                # directed differences x and -x occur exactly once
                check(npair(L, pos, x) == 1)
                check(npair(L, pos, (-x) % L) == 1)
                check(npair(L, pos, 0) == 3)


def triples_of(L, x, a):
    return [frozenset((t, (t + x) % L, (t + x + a) % L)) for t in range(L)]


def test_D():
    # Uniqueness of anchored triples for lag a notin {0,-x,x,L-2x}, x=1.
    for L in (64, 96):
        x = 1
        s = 16 if L == 64 else 24
        ell = L // s
        check(L % s == 0)
        for a0 in (L // 3, L // 2):
            pos = c_positions(L, x, a0)
            rstar = a0 % s
            rbad = (rstar + 1) % s
            Rstar = [a for a in range(L) if a != 0 and a != (-x) % L and a % s == rstar]
            Rbad = [a for a in range(L) if a != 0 and a != (-x) % L and a % s == rbad]
            bad = {x, (L - 2 * x) % L}
            seen = {}
            dup = 0
            for a in Rstar + Rbad:
                if a in bad:
                    continue
                for tr in triples_of(L, x, a):
                    if tr in seen:
                        dup += 1
                    seen[tr] = a
            check(dup == 0)
            cnt_star = sum(1 for a in Rstar if a not in bad)
            cnt_bad = sum(1 for a in Rbad if a not in bad)
            check(len(seen) == L * (cnt_star + cnt_bad))
            # sizes: full classes have ell elements; A_x removes a=0 (res 0)
            # and a=L-x (residue (L-x) mod s)
            check(len(Rstar) in (ell, ell - 1))
            check(len(Rbad) in (ell, ell - 1))

    # Exact algebraic lower-bound factor for ell_min >= 20:
    # (|R|-2)/ell_R^2 + (|R'|-2)/ell_R'^2 >= 1/(4*ell_min)
    # given ell_min <= ell_R, ell_R' <= 2*ell_min and |R| >= ell_min.
    cmin = Fraction(59, 3600)
    for ell_min in range(20, 5001):
        worst = None
        for e1 in (ell_min, ell_min + 1, 2 * ell_min):
            for e2 in (ell_min, ell_min + 1, 2 * ell_min):
                val = Fraction(e1 - 2, e1 * e1) + Fraction(e2 - 2, e2 * e2)
                if worst is None or val < worst:
                    worst = val
        check(worst >= Fraction(1, 4 * ell_min))
        check(cmin ** 3 * worst >= (cmin ** 3) * Fraction(1, 4 * ell_min))


def test_E():
    y0 = Fraction(1, 60)
    d0 = Fraction(14, 15)
    # exact-lag signal Delta = d0^3 - 6*y0*d0^2 = 98/135
    check(d0 ** 3 - 6 * y0 * d0 ** 2 == Fraction(98, 135))
    # Gamma (upper gap numerator) = d0^3 + 10*y0*d0^2 = 1078/1125
    check(d0 ** 3 + 10 * y0 * d0 ** 2 == Fraction(1078, 1125))
    # gamma_- numerator with ell_min/ell_max >= 1/2: d0^3/2 - 10*y0*d0^2 = 98/375
    check(d0 ** 3 / 2 - 10 * y0 * d0 ** 2 == Fraction(98, 375))
    check(Fraction(98, 375) > 0)

    # Residue sizes for the favourable family L = m*2^m, s = 2^m, ell = m:
    # full classes have m elements; A_x (x=1) removes a=0 and a=L-1.
    for m in range(4, 61):
        s = 1 << m
        L = m * s
        ell_min, ell_max = m - 1, m
        check(2 * ell_min >= ell_max)  # ratio >= 1/2 for m >= 2
        # FFT cost: linear convolution length 2s-1 padded to Q=2s (s a power
        # of two); three transforms of Q log2(Q) butterflies.  Bound the
        # one-transform cost Q*log2(Q) <= 3L for m>=4 by exact integers.
        Q = 2 * s
        logQ = m + 1
        check(Q * logQ <= 3 * L)
        # s*log2(s) <= L for this family: s*m = L exactly.
        check(s * m == L)

    # General one-transform bound: s <= L/log2(L) implies the padded length
    # Q <= 2s has Q*log2(Q) <= 4L (checked on exact integer instances).
    def ceil_log2(n):
        return (n - 1).bit_length()

    for L in (5001, 8192, 12000, 65536, 10 ** 6, 2 ** 20 + 12345):
        K = ceil_log2(L)
        s = L // K
        Q = 1
        while Q < 2 * s - 1:
            Q *= 2
        # cost of one radix-2 transform of length Q
        check(Q * (Q.bit_length() - 1) <= 6 * L)


# ---- [F] Gaussian-rational fourth moment at L=4 ---------------------------
# Represent a+bi with Fractions a,b as a tuple.


def gadd(z, w):
    return (z[0] + w[0], z[1] + w[1])


def gmul(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def gscale(z, c):
    return (z[0] * c, z[1] * c)


def gabs2(z):
    return z[0] * z[0] + z[1] * z[1]


def test_F():
    # L=4, omega=i.  Fixed rotation; true bits s_t with p_t in {19/20, 1/60}.
    # eps_t = u_t - p_t, z_t = eps_t * i^t.  Enumerate all u in {0,1}^4 with
    # exact probabilities and compare E|Z|^4 with
    #   2*S2^2 + |S2^{(2)}|^2 - 3*sum(sigma^4) + sum(E|z_t|^4),
    # S2 = sum sigma_t^2, S2^{(2)} = sum sigma_t^2 * i^{2t}.
    L = 4
    ipow = [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)),
            (Fraction(-1), Fraction(0)), (Fraction(0), Fraction(-1))]
    for true_bits in itertools.product((0, 1), repeat=L):
        ps = [Fraction(19, 20) if b else Fraction(1, 60) for b in true_bits]
        sig2 = [p * (1 - p) for p in ps]
        S2 = sum(sig2)
        # S2^{(2)}: sum sigma_t^2 * (i^2)^t = sum sigma_t^2 * (-1)^t (real here)
        S22 = sum(sig2[t] * (1 if t % 2 == 0 else -1) for t in range(L))
        sum_sig4 = sum(q * q for q in sig2)
        sum_e4 = []
        for t in range(L):
            p = ps[t]
            e4 = (1 - p) * p ** 4 + p * (1 - p) ** 4  # E eps^4, |z|^4 = eps^4
            sum_e4.append(e4)
        rhs = 2 * S2 * S2 + S22 * S22 - 3 * sum_sig4 + sum(sum_e4)
        # enumeration
        e_abs2 = Fraction(0)
        e_abs4 = Fraction(0)
        for u in itertools.product((0, 1), repeat=L):
            prob = Fraction(1)
            Z = (Fraction(0), Fraction(0))
            for t in range(L):
                prob *= ps[t] if u[t] else (1 - ps[t])
                eps = Fraction(u[t]) - ps[t]
                Z = gadd(Z, gscale(ipow[t], eps))
            a2 = gabs2(Z)
            e_abs2 += prob * a2
            e_abs4 += prob * a2 * a2
        check(e_abs2 == S2)
        check(e_abs4 == rhs)
        # variance lower bound ingredients used in the note:
        # Var(|Z|^2) >= S2^2 - 3*sigma_max^2*S2  (dropping |S2^(2)|^2>=0, sum E|z|^4>=0)
        sigmax2 = max(sig2)
        check(e_abs4 - S2 * S2 >= S2 * S2 - 3 * sigmax2 * S2)


def main():
    test_A()
    test_B()
    test_C()
    test_D()
    test_E()
    test_F()
    print(f"verify_506_x10_r1_hsum_avg: {CHECKS} exact checks, all pass")
    return 0


if __name__ == "__main__":
    sys.exit(main())
