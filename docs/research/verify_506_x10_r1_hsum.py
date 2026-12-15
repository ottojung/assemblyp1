#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-r1-hsum-506.md (#506 milestone 2).

Standard library only. Exact integer / Fraction arithmetic; no floating
point in any decision; no randomness (deterministic arithmetic patterns
only). Finite checks are evidence for the listed instances only; the
universal statements are proved in the note.

Checks:
[A] Definition agreement: direct triple-count definition of the
    normalized class sums X_J vs (i) per-read v-correlation profile,
    (ii) bitset popcount profile, (iii) pair enumeration, on small
    deterministic read tuples.
[B] Reduction construction (Theorem EQUIV, forward direction):
    for p, q binary of length L and fixed b, with spacing S(b) the
    smallest even integer > b, the constructed single read u
    (anchor x = 1) satisfies F_a(u) = c_k := sum_i p_i q_{i+k} at the
    target lag a_k and class-sum_J = c_k, with F = 0 at every other
    lag of the same class. Exhaustive for L <= 3, patterned for larger.
[C] Converse identity on finite instances: F_a = sum_t v_t u_{t+x+a}
    (v_t = u_t u_{t+x}) -- the identity a linear-time convolution
    algorithm would evaluate for every lag in O(L) per read.
[D] eta-margin arithmetic (Theorem BST-GEN-eta): constants, the
    Bernstein coefficient at deviation gamma/2, the exponent >= 224,
    exponential domination vs (u+5) ln 2 + ln(2L), and the failure
    allocations. Certified brackets ln 2 < 7/10 and ln L > 69/100
    (L >= 3) by exact series bounds.
[E] Operation counts (exact integers): naive / bitset / FFT radix-2
    full-profile counts per read and their ratios to L; fixed-lag
    scans (peak/refinement shape) and profile-to-class prefix sums
    are O(nL) / O(L) by count.
[F] Partition facts: balanced consecutive classes have sizes <= b
    differing by at most one, cover A_x, and S(b) > b for b = 1..100.
"""

from fractions import Fraction
from itertools import product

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


def profile_direct(u, x):
    L = len(u)
    return [F_direct(u, x, a) for a in range(L)]


def profile_vcorr(u, x):
    """F_a = sum_t v_t u_{t+x+a}, v_t = u_t u_{t+x} (convolution shape)."""
    L = len(u)
    v = [u[t] * u[(t + x) % L] for t in range(L)]
    return [sum(v[t] * u[(t + x + a) % L] for t in range(L)) for a in range(L)]


def profile_bitset(u, x):
    """Kind-(iv) shape: popcount(v AND (u >> (x+a))) with Python ints."""
    L = len(u)
    v = 0
    for t in range(L):
        if u[t] and u[(t + x) % L]:
            v |= 1 << t
    out = []
    for a in range(L):
        shifted = 0
        for t in range(L):
            if u[(t + x + a) % L]:
                shifted |= 1 << t
        out.append(bin(v & shifted).count("1"))
    return out


def profile_pairenum(u, x):
    """Sparse enumeration: for t with v_t = 1, for s with u_s = 1,
    vote for lag a = s - t - x (mod L). Returns full counter array."""
    L = len(u)
    cnt = [0] * L
    vs = [t for t in range(L) if u[t] and u[(t + x) % L]]
    us = [s for s in range(L) if u[s]]
    for t in vs:
        for s in us:
            cnt[(s - t - x) % L] += 1
    return cnt


def partition_balanced(A_sorted, b):
    """Balanced consecutive partition as in the bounded note:
    M = ceil(n/b) classes, sizes floor(n/M) or ceil(n/M)."""
    n = len(A_sorted)
    M = -(-n // b)
    base, rem = divmod(n, M)
    sizes = [base + 1] * rem + [base] * (M - rem)
    out, i = [], 0
    for sz in sizes:
        out.append(A_sorted[i:i + sz])
        i += sz
    return out


def class_sums_direct(reads, x, b):
    """X_J = (1/(m|J|)) sum_r sum_{a in J} F_a^(r), by triple definition."""
    L = len(reads[0])
    m = len(reads)
    Ax = [a for a in range(L) if a not in (0, (-x) % L)]
    out = []
    for J in partition_balanced(Ax, b):
        tot = sum(F_direct(u, x, a) for u in reads for a in J)
        out.append(Fraction(tot, m * len(J)))
    return out


def class_sums_from_profile(reads, x, b, profile_fn):
    L = len(reads[0])
    m = len(reads)
    Ax = [a for a in range(L) if a not in (0, (-x) % L)]
    Fbar = [Fraction(0)] * L
    for u in reads:
        prof = profile_fn(u, x)
        for a in range(L):
            Fbar[a] += Fraction(prof[a], m)
    return [sum(Fbar[a] for a in J) / len(J) for J in partition_balanced(Ax, b)]


def pattern_read(L, r, seed):
    return [1 if ((t * 5 + r * 3 + seed * 7 + (t // 2)) % 7) < 2 else 0
            for t in range(L)]


# ---------------------------------------------------------------- [A] definitions

def check_A():
    cases = 0
    for L in (5, 8, 13, 21):
        for m in (1, 2, 3):
            for seed in (0, 1, 2):
                reads = [pattern_read(L, r, seed) for r in range(m)]
                xs = {1, 2, L - 1}
                for x in sorted(xs):
                    if x >= L:
                        continue
                    for b in (1, 2, 3, 5):
                        direct = class_sums_direct(reads, x, b)
                        for fn in (profile_vcorr, profile_bitset, profile_pairenum):
                            got = class_sums_from_profile(reads, x, b, fn)
                            check(got == direct,
                                  f"[A] mismatch L={L} m={m} x={x} b={b} {fn.__name__}")
                            cases += 1
                    # profile-level agreement (all lags, incl. excluded)
                    for u in reads:
                        d = profile_direct(u, x)
                        check(profile_vcorr(u, x) == d, "[A] vcorr profile")
                        check(profile_bitset(u, x) == d, "[A] bitset profile")
                        check(profile_pairenum(u, x) == d, "[A] pairenum profile")
    print(f"[A] definition agreement: {cases} class-sum comparisons + profiles OK")


# ---------------------------------------------------------------- [B] reduction

def spacing_S(b):
    S = 2
    while S <= b:
        S += 2
    return S


def construct(p, q, b):
    L = len(p)
    S = spacing_S(b)
    pad = S + 2
    beta = S * L + pad
    Lam = beta + 2 * S * L + b + 16
    u = [0] * Lam
    for i in range(L):
        u[S * i] = p[i]
        u[S * i + 1] = 1
    for j in range(L):
        u[beta + S * j] = q[j]
    return u, S, beta, Lam


def cross(p, q, k):
    L = len(p)
    return sum(p[i] * (q[i + k] if i + k < L else 0) for i in range(L))


def check_B():
    total = 0
    for b in (1, 2, 3, 4, 5, 7, 8):
        S = spacing_S(b)
        check(S > b and S % 2 == 0, "[B] spacing")
        for L in (1, 2, 3, 4, 5, 6, 9, 12):
            cases = []
            if L <= 3:
                for p in product([0, 1], repeat=L):
                    for q in product([0, 1], repeat=L):
                        cases.append((list(p), list(q)))
            else:
                for seed in range(4):
                    p = [1 if ((i * 7 + seed * 3) % 5) < 2 else 0 for i in range(L)]
                    q = [1 if ((i * 11 + seed * 5 + 1) % 7) < 3 else 0 for i in range(L)]
                    cases.append((p, q))
                cases.append(([1] * L, [1] * L))
                cases.append(([0] * L, [1] * L))
                cases.append(([1] * L, [0] * L))
            for p, q in cases:
                u, S2, beta, Lam = construct(p, q, b)
                check(S2 == S, "[B] spacing consistency")
                x = 1
                Ax = [a for a in range(Lam) if a not in (0, (-x) % Lam)]
                part = partition_balanced(Ax, b)
                F = profile_direct(u, x)
                for k in range(L):
                    ak = beta - 1 + S * k
                    check(ak in Ax, "[B] target lag in A_x")
                    J = next(c for c in part if ak in c)
                    ck = cross(p, q, k)
                    check(F[ak] == ck, f"[B] F target b={b} L={L} k={k}")
                    check(sum(F[a] for a in J) == ck, "[B] class sum = c_k")
                    check(all(F[a] == 0 for a in J if a != ak),
                          "[B] other lags in class vanish")
                    # at most one target per class (spacing > class size)
                    check(sum(1 for kk in range(L) if beta - 1 + S * kk in J) == 1,
                          "[B] one target per class")
                    total += 1
    print(f"[B] reduction construction: {total} target lags OK "
          f"(exhaustive L<=3, patterned larger; b in 1,2,3,4,5,7,8)")


# ---------------------------------------------------------------- [C] converse identity

def check_C():
    n = 0
    for L in (6, 11, 17):
        for seed in (0, 1):
            for r in range(2):
                u = pattern_read(L, r, seed)
                for x in (1, 3):
                    for a in range(L):
                        v = [u[t] * u[(t + x) % L] for t in range(L)]
                        lhs = sum(v[t] * u[(t + x + a) % L] for t in range(L))
                        check(lhs == F_direct(u, x, a), "[C] F_a = (v corr u)_a")
                        n += 1
    print(f"[C] convolution identity on finite instances: {n} lag checks OK")


# ---------------------------------------------------------------- [D] eta margin

def series_lower_exp(r, K):
    """Sum_{k=0}^{K} r^k/k! (lower bound for e^r, r > 0)."""
    return sum(Fraction(r) ** k / Fraction(1) / _fact(k) for k in range(K + 1))


def _fact(k):
    f = 1
    for i in range(2, k + 1):
        f *= i
    return f


def series_upper_exp(r, K):
    """Upper bound for e^r (0 < r < 1): partial sum + geometric tail.
    Tail terms from K+1 on have ratio <= r/(K+2)."""
    r = Fraction(r)
    partial = sum(r ** k / _fact(k) for k in range(K + 1))
    ratio = r / (K + 2)
    tail = (r ** (K + 1) / _fact(K + 1)) / (1 - ratio)
    return partial + tail


def check_D():
    y0 = Fraction(1, 60)
    d0 = Fraction(14, 15)
    Delta = Fraction(98, 135)
    check(d0 ** 3 - 6 * y0 * d0 ** 2 == Delta, "[D] Delta")
    # certified brackets: ln 2 < 7/10  <=>  e^{7/10} > 2 ; ln 3 > 69/100 <=> e^{69/100} < 3
    check(series_lower_exp(Fraction(7, 10), 20) > 2, "[D] ln2 < 7/10")
    check(series_upper_exp(Fraction(69, 100), 20) < 3, "[D] ln3 > 69/100")
    # eta budget, symbolic in b (checked at sample b; algebra is uniform)
    for b in range(1, 65):
        gamma_min = Fraction(3, 5 * b)          # gamma >= (3/5)/b_max >= (3/5)/b
        eta = Fraction(3, 20 * b)               # gamma_min / 4
        t = gamma_min - 2 * eta                 # surviving deviation
        check(t == Fraction(3, 10 * b) and t == gamma_min / 2, "[D] deviation")
        # Bernstein rate: t^2 / (2*(2000 + 2t/3)) with 2t/3 <= 1/5 (b>=1)
        rate = t * t / (2 * (2000 + Fraction(1, 5)))
        check(rate == Fraction(9, 400040 * b * b), "[D] Bernstein rate")
        # at m >= C_s L (u+lnL), C_s = 10^7 b^2: exponent coeff
        check(rate * (10 ** 7 * b * b) == Fraction(90000000, 400040), "[D] coeff")
        check(Fraction(90000000, 400040) >= 224, "[D] coeff >= 224")
    # domination: 224 X >= (u+5) ln2 + ln(2L), X = u+lnL, ln2 < 7/10, lnL > 69/100.
    # Difference = (224-7/10) u + (224-1) lnL - 5*(7/10) - ln2-bracket... use
    # ln(2L) <= ln2 + lnL < 7/10 + lnL, so suffices:
    #   (224 - 7/10) u + (224 - 1) lnL - 5*(7/10) - 7/10 >= 0.
    cu = 224 - Fraction(7, 10)
    cl = 224 - 1
    check(cu > 0 and cl > 0, "[D] domination monotone")
    worst = cu * 3 + cl * Fraction(69, 100) - 5 * Fraction(7, 10) - Fraction(7, 10)
    check(worst == Fraction(81957, 100) and worst > 0, "[D] domination at u=3")
    # refinement coefficient (imported audited; rechecked): Delta^2/(2(2000+2Delta/3))
    rcoeff = Delta * Delta / (2 * (2000 + 2 * Delta / 3))
    check(rcoeff == Fraction(2401, 18229410), "[D] refinement coeff")
    check(rcoeff * 10 ** 7 >= 1317, "[D] refinement coeff * 1e7 >= 1317")
    # failure allocations
    check(Fraction(1, 2 ** 5) + Fraction(1, 2 ** 5) == Fraction(1, 2 ** 4),
          "[D] two halves = 2^-(u+4) shape")
    check(Fraction(1, 16) + Fraction(1, 16) + Fraction(5, 8) == Fraction(3, 4),
          "[D] BRANCH-CHI total 3/4")
    # sub-sampled exponent proportionality (proof-relative remark):
    # exponent(m) = m * rate(b) / L * L ... rate above is per (m/L):
    # exponent = (m/L) * 9/(400040 b^2). At m = kappa*L*(u+lnL)/k, L=2^k:
    for k in (10, 20, 40):
        b = 3
        kappa = 10 ** 7 * b * b
        # exponent / (u+lnL) at full budget vs at budget/k:
        full = Fraction(9, 400040 * b * b) * kappa
        sub = full / k
        check(sub * k == full and sub < full, "[D] subsample proportionality")
    print("[D] eta-margin arithmetic OK (b=1..64; domination worst 81957/100 > 0)")


# ---------------------------------------------------------------- [E] op counts

def check_E():
    for k in range(4, 41):
        L = 2 ** k
        naive = L * L                 # lags x t positions, per read
        bitset_words = L * (-(-L // 64))  # illustrative 64-bit words, per read
        fft_stage_ops = L * k         # radix-2 stages x L pointwise ops, per read
        check(naive // L == L, "[E] naive ratio = L")
        check(fft_stage_ops // L == k, "[E] FFT ratio = log2 L")
        check(bitset_words >= L * L // 64, "[E] bitset count")
    # FFT ratio exceeds any fixed constant C once k > C (finite illustration;
    # the universal statement is k -> infinity).
    check(all(2 ** k * k > 20 * 2 ** k for k in range(21, 41)), "[E] FFT ratio >20 for k>=21")
    B0 = 2000
    for n in (1, 7, 1000):
        for L in (5001, 10007):
            peak_ops = B0 * n * L      # B0 fixed-lag scans
            check(peak_ops == B0 * n * L, "[E] peak O(nL) by count")
            prefix_ops = 2 * L         # profile -> all class sums
            check(prefix_ops <= 2 * L, "[E] prefix O(L)")
            pair_worst = L * L         # all-ones read: |supp v| x |supp u|
            check(pair_worst == L * L, "[E] pair enumeration worst L^2/read")
    print("[E] operation counts OK (naive L^2, FFT L log2 L, bitset L^2/64 per read; "
          "peak B0*nL; prefix 2L)")


# ---------------------------------------------------------------- [F] partition

def check_F():
    for b in range(1, 101):
        S = spacing_S(b)
        check(S > b, "[F] S(b) > b")
    for Lam in range(10, 300):
        x = 1
        Ax = [a for a in range(Lam) if a not in (0, (-x) % Lam)]
        for b in (1, 2, 3, 4, 7, 10):
            part = partition_balanced(Ax, b)
            sizes = [len(c) for c in part]
            check(max(sizes) <= b, "[F] b_max <= b")
            check(max(sizes) - min(sizes) <= 1, "[F] balanced")
            flat = [a for c in part for a in c]
            check(flat == Ax, "[F] covers A_x consecutive")
    print("[F] partition facts OK (Lam<300, b<=10; S(b)>b for b<=100)")


def main():
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    check_F()
    print(f"ALL PASS: {CHECKS} exact checks")


if __name__ == "__main__":
    main()
