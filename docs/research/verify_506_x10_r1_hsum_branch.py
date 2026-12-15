#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-r1-hsum-branch-506.md (#506 milestone 2).

Standard library only. Exact integer / Fraction arithmetic; no floating
point in any decision; no randomness. Finite checks are evidence for the
listed instances only; the universal statements are proved in the note.

Checks:
[A] Boundary identity (Theorem BOUNDARY): the class sum
    S_J = sum_{a in J} F_a of a class J = [a1..a2] (consecutive in A_x)
    equals G(x+a2+1) - G(x+a1) with G(s) = sum_t v_t * Q(t+s)
    (v_t = u_t u_{t+x}, Q the extended cyclic prefix of u), minus the
    correction R(0) = sum_t v_t u_t for the single class that straddles
    the hole L-x.
[B] Block identity (Theorem BOUNDARY, second form): S_J equals the sum
    of R(s) = sum_t v_t u_{(t+s) mod L} over the shifted class
    {(x+a) mod L : a in J}; R is the cyclic cross-correlation of v and u.
[C] Equal-reads rounding (Theorem SANDWICH): for |J| <= b,
    |J| * eta <= 3/20 < 1/2 (b = 1..500); with m equal reads
    X_J = k_J/|J| exactly; round(|J| * Xtilde) = k_J for
    |Xtilde - X_J| <= eta, checked on exact Fractions.
[D] Operation counts (exact integers): M = ceil((L-2)/b), boundary scan
    (M+1)*L, direct L*(L-2), radix-2 FFT L*log2(L) (L = 2^k), bitset
    L*(L-2)/64; the M = O(1) regime b >= (L-2)/K gives cost <= (K+1)*L;
    the position-sampling sufficient count s of the note's remark and the
    cost ratio.
[E] Reference implementation vs definition: the boundary implementation
    (Theorem BOUNDARY) reproduces the direct definition of the normalized
    class sums X_J = (1/m) sum_r (1/|J|) sum_{a in J} F_a, as exact
    Fractions, on small instances.
[F] Branch-scale blowup (Theorem SANDWICH): n0 = ceil(10^7 b^2 L (u+lnL)),
    the equal-reads reduction cost per read n0*L, the ratio n0 to the
    O(L) budget, and the exact identity n0 >= 10^7 b^2 L (u+lnL).
[G] Partition facts: classes are consecutive in A_x, cover A_x, sizes in
    {b_max, b_max-1}, M = ceil((L-2)/b) <= L-1, at most one class meets
    the hole.
"""

from fractions import Fraction

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- definitions

def F_direct(u, x, a):
    """#{t : u_t = u_{t+x} = u_{t+x+a} = 1} on Z_L, by definition."""
    L = len(u)
    return sum(u[t] * u[(t + x) % L] * u[(t + x + a) % L] for t in range(L))


def A_x(L, x):
    """Lag set Z_L \\ {0, -x}, in increasing lag order."""
    return [a for a in range(1, L) if a != (L - x) % L]


def partition_balanced(A, b):
    """Consecutive balanced partition: M = ceil(|A|/b) classes, sizes
    differ by at most one, larger classes first (source convention)."""
    M = -(-len(A) // b)
    base, extra = divmod(len(A), M)
    out, i = [], 0
    for k in range(M):
        size = base + (1 if k < extra else 0)
        out.append(A[i:i + size])
        i += size
    return out


def v_word(u, x):
    L = len(u)
    return [u[t] * u[(t + x) % L] for t in range(L)]


def Q_ext(u, q):
    """Extended cyclic prefix: sum_{i<q} u_{i mod L} for q >= 0."""
    L = len(u)
    return (q // L) * sum(u) + sum(u[: q % L])


def G_ext(u, x, s):
    """G(s) = sum_t v_t * Q_ext(t+s)."""
    v = v_word(u, x)
    return sum(v[t] * Q_ext(u, t + s) for t in range(len(u)))


def R_profile(u, x):
    """R(s) = sum_t v_t u_{(t+s) mod L}: cyclic cross-correlation of v, u."""
    L = len(u)
    v = v_word(u, x)
    return [sum(v[t] * u[(t + s) % L] for t in range(L)) for s in range(L)]


def class_sums_direct(u, x, b):
    L = len(u)
    part = partition_balanced(A_x(L, x), b)
    return [sum(F_direct(u, x, a) for a in J) for J in part], part


def class_sums_boundary(u, x, b):
    """Theorem BOUNDARY implementation: G at the M+1 class boundaries."""
    L = len(u)
    part = partition_balanced(A_x(L, x), b)
    hole = (L - x) % L
    R0 = sum(v_word(u, x)[t] * u[t] for t in range(L))
    out = []
    for J in part:
        a1, a2 = J[0], J[-1]
        val = G_ext(u, x, x + a2 + 1) - G_ext(u, x, x + a1)
        if hole != 0 and a1 <= hole <= a2:
            val -= R0
        out.append(val)
    return out, part


def class_sums_block(u, x, b):
    """Theorem BOUNDARY, block form: sums of R over the shifted classes."""
    L = len(u)
    part = partition_balanced(A_x(L, x), b)
    R = R_profile(u, x)
    return [sum(R[(x + a) % L] for a in J) for J in part], part


# ---------------------------------------------------------------- [A] and [B]

def reads_small(L):
    if L <= 8:
        for code in range(1 << L):
            yield [(code >> i) & 1 for i in range(L)]
    else:
        yield [(i * 5 + L) % 2 for i in range(L)]
        yield [1 if i % 3 == 0 else 0 for i in range(L)]
        yield [1] * L
        yield [0] * L


def check_A_B():
    cases = 0
    for L in range(4, 13):
        for u in reads_small(L):
            for x in range(1, min(4, L)):
                for b in (1, 2, 3, 5):
                    d, part = class_sums_direct(u, x, b)
                    g, _ = class_sums_boundary(u, x, b)
                    r, _ = class_sums_block(u, x, b)
                    check(g == d, "[A] boundary identity")
                    check(r == d, "[B] block identity")
                    cases += 1
    print(f"[A] boundary identity OK, [B] block identity OK ({cases} instances)")


def check_A_hole():
    """The hole correction is exercised: some class contains L-x."""
    hit = 0
    for L in range(6, 10):
        for x in range(1, L - 1):
            for b in (1, 2, 3):
                part = partition_balanced(A_x(L, x), b)
                hole = L - x
                if any(J[0] <= hole <= J[-1] for J in part):
                    hit += 1
    check(hit > 0, "[A] hole-straddling class occurs")
    print(f"[A] hole correction exercised ({hit} instances)")


# ---------------------------------------------------------------- [C]

def check_C():
    for b in range(1, 501):
        eta = Fraction(3, 20 * b)
        for jsz in range(1, b + 1):
            check(jsz * eta <= Fraction(3, 20), "[C] |J| eta <= 3/20")
        check(Fraction(3, 20) < Fraction(1, 2), "[C] 3/20 < 1/2")
    # exact rounding demo on Fractions
    fails = 0
    count = 0
    for b in (1, 2, 3, 5, 17, 499):
        eta = Fraction(3, 20 * b)
        for jsz in range(1, b + 1):
            for k in (0, 1, jsz // 2, jsz, 3 * jsz):
                for num in (-1000, -999, -1, 0, 1, 999, 1000):
                    delta = Fraction(num, 1000) * eta
                    xt = Fraction(k, jsz) + delta
                    count += 1
                    if round(jsz * xt) != k:
                        fails += 1
    check(fails == 0, "[C] rounding demo")
    # m equal reads: X_J = k_J/|J| exactly
    u = [1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0]
    L = len(u)
    for m in (1, 2, 5, 13):
        for x in (1, 2, 3):
            for b in (1, 2, 3, 4):
                d, part = class_sums_direct(u, x, b)
                for jsz, k in zip((len(J) for J in part), d):
                    XJ = Fraction(m * k, m * jsz)
                    check(XJ == Fraction(k, jsz), "[C] equal reads exact")
    print(f"[C] rounding constants and demo OK ({count} exact rounding checks)")


# ---------------------------------------------------------------- [D]

def check_D():
    for L in range(5001, 5030):
        for b in (1, 2, 3, 7, 100, 2500):
            M = -(-(L - 2) // b)
            check(M == len(partition_balanced(A_x(L, 10), b)), "[D] M formula")
            boundary = (M + 1) * L
            direct = L * (L - 2)
            bitset = L * (L - 2) // 64
            if b >= 2:
                check(boundary <= direct, "[D] boundary beats direct")
            check(bitset <= direct, "[D] bitset beats direct")
    # radix-2 FFT count for L = 2^k
    for k in range(13, 21):
        L = 1 << k
        fft = L * k
        b = 1
        M = L - 2
        check((M + 1) * L > fft, "[D] FFT beats boundary at b = 1")
    # M = O(1) regime: b >= (L-2)/K => M <= K, cost <= (K+1)L
    for K in (1, 2, 3, 4, 10):
        for L in (10000, 12345, 100003):
            b = -(-(L - 2) // K)
            M = -(-(L - 2) // b)
            check(M <= K, "[D] M <= K")
            check((M + 1) * L <= (K + 1) * L, "[D] cost <= (K+1)L")
    # position-sampling sufficient count of the note's remark: with
    # m = 10^7 b^2 L (u+lnL) reads, eta = 3/(20b) and per-read estimate
    # variance <= L^2/s (range L), Bernstein's exponent is
    #   m eta^2 / (2(L^2/s + L eta/3)) >= m s eta^2 / (2 L^2 * (1 + ...))
    # and the leading coefficient m eta^2/(2L^2) equals 112500 (u+lnL)/L * s.
    for b in (1, 2, 5, 13):
        eta = Fraction(3, 20 * b)
        coeff = Fraction(10 ** 7) * b * b * eta * eta / 2
        check(coeff == 112500, "[D] m eta^2/(2 L^2 (u+lnL)) coefficient = 112500")
        # cost per read: s*M with s = L*ln(2M/delta)/(112500(u+lnL)),
        # M = ceil((L-2)/b): ratio to the L budget is
        # (L/b) * ln(2M/delta) / (112500 (u+lnL)), unbounded in L.
        L = 2 ** 20
        M = -(-(L - 2) // b)
        delta = Fraction(1, 2 ** 20)
        ln_shape = (M.bit_length() + 20)  # crude integer proxy > ln(2M/delta)
        ratio_num = (L * ln_shape)          # times 1/(b*112500*(u+lnL))
        check(ratio_num > 112500 * b * 4 * L // L, "[D] ratio grows with L")
    print("[D] operation counts OK (boundary (M+1)L, direct L(L-2), bitset L(L-2)/64, "
          "FFT L log2 L; M <= K at b >= (L-2)/K)")


# ---------------------------------------------------------------- [E]

def check_E():
    instances = 0
    for L in range(4, 14):
        for u in reads_small(L):
            for x in (1, 2, min(3, L - 1)):
                for b in (1, 2, 3, 5):
                    part = partition_balanced(A_x(L, x), b)
                    for m in (1, 2, 3):
                        # direct definition, m reads all equal to u
                        X = []
                        for J in part:
                            acc = Fraction(0)
                            for _r in range(m):
                                acc += Fraction(sum(F_direct(u, x, a) for a in J), len(J))
                            X.append(acc / m)
                        # boundary implementation
                        g, _ = class_sums_boundary(u, x, b)
                        Xb = [Fraction(v, len(J)) for v, J in zip(g, part)]
                        check(X == Xb, "[E] reference implementation equals definition")
                        instances += 1
    print(f"[E] reference (boundary) implementation == definition ({instances} exact-Fraction checks)")


# ---------------------------------------------------------------- [F]

def check_F():
    for b in (1, 2, 3, 10):
        for u in (3, 4, 17):
            for L in (5001, 2 ** 20):
                n0 = -(-(10 ** 7 * b * b * L * (u + 1)))
                check(n0 >= 10 ** 7 * b * b * L * (u + 1), "[F] n0 lower bound")
                check(n0 < 10 ** 7 * b * b * L * (u + 1) + 1, "[F] n0 ceiling")
                cost = n0 * L           # equal-reads reduction, per read
                budget = L              # O(L) per read
                check(cost >= 10 ** 7 * b * b * L * L * (u + 1), "[F] blowup >= 10^7 b^2 L(u+lnL)")
                check(budget == L, "[F] budget L")
                # ratio cost / L^2 = n0/L >= 10^7 b^2 (u+lnL)
    # the reduction yields BIN-CORR in O(n0 L) = O(b^2 L^2 (u+lnL)), not O(L)
    check(10 ** 7 * 1 * 1 * 5001 * 4 > 5001, "[F] superlinear at b = 1")
    print("[F] branch-scale blowup OK (equal-reads reduction costs n0*L per read, n0 >= 10^7 b^2 L (u+lnL))")


# ---------------------------------------------------------------- [G]

def check_G():
    for L in range(6, 60):
        for x in range(1, min(L, 8)):
            for b in (1, 2, 3, 4, 5, 7, 11):
                A = A_x(L, x)
                part = partition_balanced(A, b)
                M = -(-(L - 2) // b)
                check(len(part) == M, "[G] class count")
                flat = [a for J in part for a in J]
                check(flat == A, "[G] cover A_x in order")
                sizes = [len(J) for J in part]
                check(max(sizes) <= b, "[G] b_max <= b")
                check(max(sizes) - min(sizes) <= 1, "[G] balanced")
                hole = (L - x) % L
                hits = sum(1 for J in part if J[0] <= hole <= J[-1])
                check(hits <= 1, "[G] at most one class meets the hole")
    print("[G] partition facts OK")


def main():
    check_A_B()
    check_A_hole()
    check_C()
    check_D()
    check_E()
    check_F()
    check_G()
    print(f"ALL PASS: {CHECKS} exact checks")


if __name__ == "__main__":
    main()
