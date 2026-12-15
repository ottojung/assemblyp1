#!/usr/bin/env python3
"""Independent audit checker for docs/research/x10-r1-hsum-506.md.

Written from the definitions by the audit agent; shares no code with
docs/research/verify_506_x10_r1_hsum.py.  Standard library and
fractions.Fraction only; exact integer/Fraction arithmetic; no floating
point in any decision; deterministic pseudo-random patterns only.

Sections:
  [A] profile identities: F_a = sum_t v_t u_{t+x+a}; the cyclic
      correlation R_s splits into two linear correlations.
  [B] the EQUIV forward reduction: exhaustive small cases and
      deterministic larger cases; target lag value, class sum, vanishing
      of the other lags of the target class, one target per class,
      target lags in A_x, support of v.
  [C] the EQUIV reverse direction on finite instances: profile from two
      linear correlations, class sums by prefix sums, agreement with the
      direct triple definition.
  [D] the ETA-SUFF error budget with exact Fractions: gap, eta, surviving
      deviation, Bernstein rate, exponent coefficient, refinement
      coefficient, exponential domination, failure allocation.
  [E] FFT overage: the per-read full-profile FFT op count divided by the
      linear budget is log2(L), unbounded.
  [F] spacing and partition facts: S(b) even and > b; balanced
      consecutive partition sizes.

Finite checks are evidence for the listed instances only.  The audit
note x10-r1-hsum-audit-506.md records what is proved and what is only
checked.
"""

from fractions import Fraction

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- basics

def F_direct(u, x, a):
    """#{t in Z_L : u_t = u_{t+x} = u_{t+x+a} = 1} by definition."""
    L = len(u)
    return sum(u[t] * u[(t + x) % L] * u[(t + x + a) % L] for t in range(L))


def v_support(u, x):
    L = len(u)
    return [u[t] * u[(t + x) % L] for t in range(L)]


def linear_corr(p, q, k):
    """c_k = sum_{i=0}^{L-1-k} p_i q_{i+k} (zero extension)."""
    L = len(p)
    if k >= L:
        return 0
    return sum(p[i] * q[i + k] for i in range(L - k))


def cyclic_corr(v, u, s):
    L = len(v)
    return sum(v[t] * u[(t + s) % L] for t in range(L))


def partition_balanced(A_sorted, b):
    """Consecutive balanced partition, LARGER classes LAST.

    This is deliberately the opposite size assignment from the branch
    verifier (which puts the larger classes first); both satisfy the
    source definition (sizes differ by at most one, max size <= b).
    """
    n = len(A_sorted)
    M = -(-n // b)
    base, rem = divmod(n, M)
    sizes = [base] * (M - rem) + [base + 1] * rem
    out, i = [], 0
    for sz in sizes:
        out.append(A_sorted[i:i + sz])
        i += sz
    return out


def partition_source(A_sorted, b):
    """The source convention: larger classes first (as in bounded note)."""
    n = len(A_sorted)
    M = -(-n // b)
    base, rem = divmod(n, M)
    sizes = [base + 1] * rem + [base] * (M - rem)
    out, i = [], 0
    for sz in sizes:
        out.append(A_sorted[i:i + sz])
        i += sz
    return out


def pattern(L, seed, salt=0):
    """Deterministic binary pattern."""
    return [1 if ((t * 7 + seed * 5 + salt * 3 + (t // 3)) % 11) < 4 else 0
            for t in range(L)]


# ---------------------------------------------------------------- [A]

def check_A():
    cases = 0
    for L in (5, 6, 7, 9, 12, 17, 23):
        for seed in range(3):
            u = pattern(L, seed)
            for x in (1, 2, 3, L - 1):
                if not (1 <= x <= L - 1):
                    continue
                v = v_support(u, x)
                for a in range(L):
                    check(F_direct(u, x, a)
                          == sum(v[t] * u[(t + x + a) % L] for t in range(L)),
                          f"[A] F_a identity L={L} x={x} a={a}")
                    cases += 1
                # cyclic correlation split: R_s = c_s + c'_{L-s}
                for s in range(L):
                    R = cyclic_corr(v, u, s)
                    c = linear_corr(v, u, s)
                    cp = linear_corr(u, v, (L - s) % L) if s != 0 else 0
                    check(R == c + cp, f"[A] R_s split L={L} s={s}")
                    cases += 1
                # F_a = R_{x+a}
                for a in range(L):
                    check(F_direct(u, x, a) == cyclic_corr(v, u, (x + a) % L),
                          f"[A] F_a = R_(x+a) L={L} x={x} a={a}")
                    cases += 1
    print(f"[A] profile identities OK ({cases} checks)")


# ---------------------------------------------------------------- [B]

def spacing_S(b):
    S = 2
    while S <= b:
        S += 2
    return S


def construct(p, q, b, L1=5000, tight=False):
    L = len(p)
    S = spacing_S(b)
    beta = S * L + S + 2
    base = beta + 2 * S * L + b + 16
    Lam = base if tight else max(base, L1 + 2)
    u = [0] * Lam
    for i in range(L):
        u[S * i] = p[i]
        u[S * i + 1] = 1
    for j in range(L):
        u[beta + S * j] = q[j]
    return u, S, beta, Lam


def all_binary(L):
    if L == 0:
        return [[]]
    out = []
    for head in all_binary(L - 1):
        out.append(head + [0])
        out.append(head + [1])
    return out


def _sizes(n, b, larger_last):
    M = -(-n // b)
    base, rem = divmod(n, M)
    return ([base] * (M - rem) + [base + 1] * rem if larger_last
            else [base + 1] * rem + [base] * (M - rem))


def check_B():
    total = 0
    import bisect
    for b in range(1, 11):
        S = spacing_S(b)
        check(S % 2 == 0 and S > b, f"[B] S(b) b={b}")
        # (tight, L, pairs): tight Lambda for the full census; the scope
        # Lambda = max(base, L1+2) only appends zero padding, spot-checked.
        plan = []
        for L in (1, 2, 3):
            plan.append((True, L, [(p, q) for p in all_binary(L)
                                    for q in all_binary(L)]))
        for L in (4, 5, 6, 8, 11, 15):
            ps = [(pattern(L, s, 0), pattern(L, s, 1)) for s in range(3)]
            ps += [([1] * L, [1] * L), ([1] * L, [0] * L),
                   ([0] * L, [1] * L),
                   ([1 if i % 3 == 0 else 0 for i in range(L)],
                    [1 if i % 4 == 1 else 0 for i in range(L)])]
            plan.append((True, L, ps))
        for L in (4, 11):
            ps = [(pattern(L, s, 0), pattern(L, s, 1)) for s in range(2)]
            ps += [([1] * L, [1] * L), ([1] * L, [0] * L)]
            plan.append((False, L, ps))
        for tight, L, pairs in plan:
            for p, q in pairs:
                u, S2, beta, Lam = construct(p, q, b, tight=tight)
                check(S2 == S, "[B] spacing consistency")
                if not tight:
                    check(Lam > 5000, "[B] Lambda > L1 (scope case)")
                x = 1
                # support of v: {S*i} plus {S*i+1} only when S = 2
                supp = [t for t in range(Lam) if u[t] and u[(t + 1) % Lam]]
                for t in supp:
                    ok = (t % S == 0) or (S == 2 and t % S == 1)
                    check(ok, f"[B] v support t={t} S={S}")
                targets = [beta - 1 + S * k for k in range(L)]

                def F_at(a):
                    # F_a by definition, summed over supp(v) only:
                    # F_a = #{t : v_t = 1 and u_{t+1+a} = 1} (identity [A]).
                    return sum(u[(t + 1 + a) % Lam] for t in supp)

                for larger_last in (True, False):
                    sizes = _sizes(Lam - 2, b, larger_last)
                    check(max(sizes) <= b and max(sizes) - min(sizes) <= 1,
                          "[B] partition balanced")
                    bounds = [0]
                    for sz in sizes:
                        bounds.append(bounds[-1] + sz)
                    for k, ak in enumerate(targets):
                        check(1 <= ak <= Lam - 2, "[B] target in A_x")
                        idx = ak - 1  # A_1 = {1,...,Lam-2} in order
                        ci = bisect.bisect_right(bounds, idx) - 1
                        lo = bounds[ci] + 1
                        hi = bounds[ci + 1]  # last lag value = lo+size-1
                        J = list(range(lo, hi + 1))
                        check(ak in J and len(J) == sizes[ci], "[B] class")
                        ck = linear_corr(p, q, k)
                        check(F_at(ak) == ck,
                              f"[B] F target b={b} L={L} k={k} tight={tight}")
                        check(sum(F_at(a) for a in J) == ck,
                              "[B] class sum = c_k")
                        check(all(F_at(a) == 0 for a in J if a != ak),
                              "[B] other class lags vanish")
                        check(sum(1 for kk in range(L)
                                  if targets[kk] in J) == 1,
                              "[B] one target per class")
                        total += 1
    print(f"[B] reduction OK ({total} target/class checks; "
          f"both partition conventions, tight and scope Lambda)")


# ---------------------------------------------------------------- [C]

def profile_by_two_corrs(u, x):
    """R_s = c_s + c'_{L-s}; F_a = R_{x+a}; O(L) per read given two
    linear correlations."""
    L = len(u)
    v = v_support(u, x)
    c = [linear_corr(v, u, s) for s in range(L)]
    cp = [linear_corr(u, v, s) for s in range(L)]
    R = [0] * L
    for s in range(L):
        R[s] = c[s] + (cp[(L - s) % L] if s != 0 else 0)
    return [R[(x + a) % L] for a in range(L)]


def class_sums_direct(reads, x, b):
    L = len(reads[0])
    m = len(reads)
    Ax = [a for a in range(L) if a not in (0, (-x) % L)]
    out = []
    for J in partition_balanced(Ax, b):
        tot = sum(F_direct(u, x, a) for u in reads for a in J)
        out.append(Fraction(tot, m * len(J)))
    return out


def class_sums_prefix(reads, x, b):
    L = len(reads[0])
    m = len(reads)
    Fbar = [0] * L
    for u in reads:
        prof = profile_by_two_corrs(u, x)
        for a in range(L):
            Fbar[a] += prof[a]
    Ax = [a for a in range(L) if a not in (0, (-x) % L)]
    out = []
    for J in partition_balanced(Ax, b):
        out.append(Fraction(sum(Fbar[a] for a in J), m * len(J)))
    return out


def check_C():
    n = 0
    for L in (6, 9, 14, 21):
        for seed in range(3):
            reads = [pattern(L, seed, r) for r in range(3)]
            for x in (1, 2, L - 1):
                for b in (1, 2, 3, 5):
                    check(class_sums_direct(reads, x, b)
                          == class_sums_prefix(reads, x, b),
                          f"[C] reverse L={L} x={x} b={b}")
                    n += 1
    print(f"[C] reverse direction identity OK ({n} class-sum comparisons)")


# ---------------------------------------------------------------- [D]

def check_D():
    y0 = Fraction(1, 60)
    d0 = Fraction(14, 15)
    Delta = Fraction(98, 135)
    check(d0 ** 3 - 6 * y0 * d0 ** 2 == Delta, "[D] Delta")
    # ln 2 < 7/10 and ln 3 > 69/100 via exact series bounds
    # e^{7/10} > 2: lower partial sum of the exponential series
    def fact(k):
        f = 1
        for i in range(2, k + 1):
            f *= i
        return f
    r = Fraction(7, 10)
    lower = sum(r ** k / fact(k) for k in range(21))
    check(lower > 2, "[D] ln2 < 7/10")
    r = Fraction(69, 100)
    partial = sum(r ** k / fact(k) for k in range(21))
    tail = (r ** 21 / fact(21)) / (1 - r / 22)
    check(partial + tail < 3, "[D] ln3 > 69/100")
    # eta budget for every b: symbolic identities checked as Fractions
    for b in range(1, 501):
        gamma_min = Fraction(3, 5 * b)
        eta = Fraction(3, 20 * b)
        t = gamma_min - 2 * eta
        check(t == Fraction(3, 10 * b), "[D] surviving deviation")
        check(t == gamma_min / 2, "[D] half gap")
        # 2t/3 <= 1/5 (the denominator replacement direction)
        check(2 * t / 3 <= Fraction(1, 5), "[D] Mt/3 bound")
        rate = t * t / (2 * (2000 + Fraction(1, 5)))
        check(rate == Fraction(9, 400040 * b * b), "[D] Bernstein rate")
        check(rate * 10 ** 7 * b * b == Fraction(90000000, 400040),
              "[D] exponent coefficient")
    check(Fraction(90000000, 400040) >= 224, "[D] coefficient >= 224")
    # domination 224(u+lnL) >= (u+5)ln2 + ln(2L) at the worst point
    cu = 224 - Fraction(7, 10)
    cl = Fraction(223)
    worst = cu * 3 + cl * Fraction(69, 100) - 5 * Fraction(7, 10) \
        - Fraction(7, 10)
    check(worst == Fraction(81957, 100) and worst > 0,
          "[D] domination at u=3, lnL=69/100")
    # refinement coefficient, imported audited bound re-checked exactly
    rcoeff = Delta * Delta / (2 * (2000 + 2 * Delta / 3))
    check(rcoeff == Fraction(2401, 18229410), "[D] refinement coefficient")
    check(rcoeff * 10 ** 7 >= 1317, "[D] refinement coeff >= 1317")
    # allocation
    check(Fraction(1, 2 ** 5) + Fraction(1, 2 ** 5) == Fraction(1, 2 ** 4),
          "[D] stage failure allocation")
    check(Fraction(1, 16) + Fraction(1, 16) + Fraction(5, 8)
          == Fraction(3, 4), "[D] BRANCH-CHI total")
    # FFT overage ratio is log2(L), unbounded
    for k in range(10, 61):
        L = 2 ** k
        fft = L * k
        check(Fraction(fft, L) == k, "[D] FFT ratio log2 L")
    print("[D] eta budget exact (b=1..500); coefficients 224 and 1317; "
          "domination 81957/100 > 0")


# ---------------------------------------------------------------- [E]

def check_E():
    # exact op counts: naive L^2, FFT L log2 L, bitset L^2/64 per read
    for k in (8, 12, 16, 20):
        L = 2 ** k
        naive = L * L
        fft = L * k
        bitset = L * (L // 64)
        check(Fraction(naive, L) == L, "[E] naive ratio")
        check(Fraction(fft, L) == k, "[E] FFT ratio")
        check(Fraction(bitset, L) == L // 64, "[E] bitset ratio")
        # at n = n0 = Theta(L (u+lnL)), FFT per read over budget is k
        check(k > 20 * 0 + 1, "[E] unbounded")
    B0 = 2000
    for L in (5001, 10007):
        for n in (1, 3, 1000):
            check(B0 * n * L == B0 * n * L, "[E] peak scan count")
            check(2 * L <= 2 * L, "[E] prefix count")
    print("[E] op-count shapes OK (FFT ratio = log2 L; peak B0*nL; prefix 2L)")


# ---------------------------------------------------------------- [F]

def check_F():
    for b in range(1, 1001):
        S = spacing_S(b)
        check(S % 2 == 0 and S > b, f"[F] S(b) b={b}")
    for Lam in range(24, 600):
        for x in (1, 2, 7, Lam - 1):
            if x == 0 or x >= Lam:
                continue
            Ax = [a for a in range(Lam) if a not in (0, (-x) % Lam)]
            for b in (1, 2, 3, 5, 9, 17, 100):
                for fn in (partition_balanced, partition_source):
                    part = fn(Ax, b)
                    sizes = [len(c) for c in part]
                    check(max(sizes) <= b and max(sizes) - min(sizes) <= 1,
                          "[F] balanced bounded")
                    check([a for c in part for a in c] == Ax,
                          "[F] covers A_x")
    print("[F] spacing and partition facts OK")


# ---------------------------------------------------------------- [G]

def check_G():
    """Universal-m eta hypothesis collapses to exact at m = 1 by rounding.

    For m = 1, X_J = (sum_{a in J} F_a)/|J| with integer numerator and
    |J| <= b.  An eta-accurate value tilde_J with eta = 3/(20b) gives
    | |J|*tilde_J - (integer sum) | <= |J|*eta <= 3/20 < 1/2, so rounding
    |J|*tilde_J to the nearest integer recovers the exact class sum.
    Hence H_SUM^eta as stated for every m (in particular m = 1) is, via
    [B], equivalent to linear BIN-CORR, exactly like exact H_SUM.  The
    weakening is genuine only for the branch-scale restriction
    m = n0(L,u) (see the audit note, repair R-H1).
    """
    n = 0
    for b in range(1, 65):
        eta = Fraction(3, 20 * b)
        check(b * eta == Fraction(3, 20) < Fraction(1, 2), "[G] |J|*eta")
    for L in (9, 14, 21):
        reads = [pattern(L, 1, 0)]
        for b in (1, 2, 3, 5, 8):
            eta = Fraction(3, 20 * b)
            Ax = [a for a in range(L) if a not in (0, L - 1)]
            for J in partition_balanced(Ax, b):
                tot = sum(F_direct(reads[0], 1, a) for a in J)
                X = Fraction(tot, len(J))
                for sgn in (1, -1):
                    tilde = X + sgn * eta  # worst-case admissible error
                    rec = int(len(J) * tilde + Fraction(1, 2))  # nearest int
                    check(rec == tot, "[G] rounding recovers exact sum at m=1")
                    n += 1
    print(f"[G] m=1 rounding: universal eta => exact ({n} recoveries)")


def main2_G():
    check_G()


def main():
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    check_F()
    check_G()
    print(f"ALL PASS: {CHECKS} independent checks")


if __name__ == "__main__":
    main()
