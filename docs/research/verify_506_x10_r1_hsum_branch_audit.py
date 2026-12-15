#!/usr/bin/env python3
"""Independent audit checker for docs/research/x10-r1-hsum-branch-506.md (#506 milestone 2).

Written from the definitions in the merged notes
(x10-r1-hsum-506.md, x10-r1-hsum-eta-506.md and their audits); shares no
code with the audited verifier verify_506_x10_r1_hsum_branch.py.
Standard library only. Exact integers / Fractions; no floating point in
any decision; no randomness. Finite checks are evidence for the listed
instances only; the universal statements are discussed in
x10-r1-hsum-branch-audit-506.md.

Sections:
[A] Theorem BOUNDARY: (i) R(s)=G(s+1)-G(s), (ii) the class-sum boundary
    formula with the single hole correction R(0), (iii) the block form
    S_J=sum_{a in J} R(x+a). Both balanced-partition placements. Also the
    periodicity facts: R is L-periodic, G is NOT L-periodic in general
    (G(s+L)=G(s)+|u|*|v|), and G exceeds the note's stated 2L^2 bound.
[B] Theorem SANDWICH: equal reads give X_J=k_J/|J| exactly; |J|*eta<=3/20
    and exact rounding; the Theta(B0*n0) factor arithmetic with certified
    ln 2 brackets.
[C] Theorem M-CONST: (M+1)L+O(L) count; M<=K iff L<=K*b+2 (exact); a
    counterexample to the note's stated range L<=(K+1)b for M<=K; the
    qualitative M<=K+1 bound on that larger range; the constant grows.
[D] BLOCK-SUM(b): M=ceil((L-2)/b); M=O(1) iff b>=(L-2)/K; the two known
    upper bounds O(ML) and O(L log L) are both upper bounds (the claimed
    "bracket" is not a lower-upper bracket); output lower bound Omega(M).
[E] Partition facts from (I-PART) and the branch-scale constants.
[F] Word-RAM magnitudes: Q<=3L, G<=3L^2, M<=L, all O(log L) bits.
"""

from fractions import Fraction

CHECKS = 0


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- definitions
# Written from the definitions; deliberately different structure/names from
# the audited verifier.

def qext(u, q):
    """Q(q) = sum_{i<q} u_{i mod L} for q >= 0, extended cyclically."""
    L = len(u)
    whole, rest = divmod(q, L)
    return whole * sum(u) + sum(u[:rest])


def vmask(u, x):
    """v_t = u_t u_{t+x}, indices in Z_L."""
    L = len(u)
    return [u[t] * u[(t + x) % L] for t in range(L)]


def rcorr(u, x, s):
    """R(s) = sum_t v_t u_{t+s}; s may be any integer (u is cyclic)."""
    return sum(vmask(u, x)[t] * u[(t + s) % len(u)] for t in range(len(u)))


def gpref(u, x, s):
    """G(s) = sum_t v_t Q(t+s); s >= 0."""
    return sum(vmask(u, x)[t] * qext(u, t + s) for t in range(len(u)))


def ftrip(u, x, a):
    """F_a(u) = #{t : u_t = u_{t+x} = u_{t+x+a} = 1}, by definition."""
    L = len(u)
    return sum(u[t] * u[(t + x) % L] * u[(t + x + a) % L] for t in range(L))


def axset(L, x):
    """A_x = Z_L \\ {0,-x}, increasing."""
    return [a for a in range(1, L) if a != (L - x) % L]


def split(seq, b, larger_first=True):
    """Balanced consecutive partition: M=ceil(|seq|/b), sizes differ by <=1."""
    n = len(seq)
    M = (n + b - 1) // b
    if M == 0:
        return []
    small, extra = divmod(n, M)
    out = []
    pos = 0
    for j in range(M):
        if larger_first:
            size = small + (1 if j < extra else 0)
        else:
            size = small + (1 if j >= M - extra else 0)
        out.append(seq[pos:pos + size])
        pos += size
    return out


def ln2_bounds(terms=12):
    """Exact rational brackets for ln 2 = 2 atanh(1/3) (my own series)."""
    lo = Fraction(0)
    for i in range(terms):
        lo += Fraction(2, 2 * i + 1) * Fraction(1, 3) ** (2 * i + 1)
    tail = Fraction(2, 2 * terms + 1) * Fraction(1, 3) ** (2 * terms + 1) / (1 - Fraction(1, 9))
    return lo, lo + tail


def reads(L, exhaustive_to=7):
    """All reads for small L, a deterministic spread otherwise."""
    if L <= exhaustive_to:
        for code in range(1 << L):
            yield [(code >> i) & 1 for i in range(L)]
    else:
        yield [1] * L
        yield [0] * L
        yield [1 if i % 2 == 0 else 0 for i in range(L)]
        yield [1 if i % 3 == 0 else 0 for i in range(L)]
        yield [(i * i + L) % 2 for i in range(L)]
        yield [1 if (i * 7 + L) % 5 < 2 else 0 for i in range(L)]


# ---------------------------------------------------------------- [A]

def check_boundary():
    instances = 0
    hole_instances = 0
    nonperiodic = 0
    over_two_l2 = 0

    for L in range(3, 10):
        for u in reads(L):
            for x in range(1, L):
                for b in (1, 2, 3, 5, 7, L):
                    for larger_first in (True, False):
                        part = split(axset(L, x), b, larger_first)
                        hole = (L - x) % L
                        r0 = rcorr(u, x, 0)
                        for J in part:
                            a1, a2 = J[0], J[-1]
                            direct = sum(ftrip(u, x, a) for a in J)
                            block = sum(rcorr(u, x, x + a) for a in J)
                            bd = gpref(u, x, x + a2 + 1) - gpref(u, x, x + a1)
                            straddles = (hole != 0 and a1 <= hole <= a2)
                            if straddles:
                                bd -= r0
                                hole_instances += 1
                            ck(direct == block, "[A] block form S_J = sum R(x+a)")
                            ck(direct == bd, "[A] boundary form with hole correction")
                            instances += 1

        # (i) and the periodicity facts on a smaller sweep
        for u in reads(L, exhaustive_to=6):
            for x in range(1, L):
                v = vmask(u, x)
                for s in range(0, 2 * L + 2):
                    ck(gpref(u, x, s + 1) - gpref(u, x, s) == rcorr(u, x, s),
                       "[A] (i) R(s) = G(s+1)-G(s)")
                    ck(rcorr(u, x, s + L) == rcorr(u, x, s),
                       "[A] R is L-periodic")
                    if gpref(u, x, s + L) != gpref(u, x, s):
                        nonperiodic += 1
                    ck(gpref(u, x, s + L) == gpref(u, x, s) + sum(u) * sum(v),
                       "[A] G(s+L) = G(s) + |u|*|v|")
                    if s <= x + L:
                        if gpref(u, x, s) > 2 * L * L:
                            over_two_l2 += 1
                        ck(gpref(u, x, s) <= 3 * L * L, "[A] G <= 3L^2")

    ck(instances > 0, "[A] instances")
    ck(hole_instances > 0, "[A] hole correction exercised")
    ck(nonperiodic > 0, "[A] G is not L-periodic in general")
    ck(over_two_l2 > 0, "[A] the note's G <= 2L^2 bound fails on an instance")
    print(f"[A] boundary/block identities OK ({instances} class instances, "
          f"{hole_instances} hole-corrected); G non-periodic ({nonperiodic} witnesses), "
          f"G > 2L^2 ({over_two_l2} witnesses), G <= 3L^2")


# ---------------------------------------------------------------- [B]

def check_sandwich():
    for b in (1, 2, 3, 5, 17, 499):
        eta = Fraction(3, 20 * b)
        for jsz in range(1, b + 1):
            ck(jsz * eta <= Fraction(3, 20), "[B] |J| eta <= 3/20")
        ck(Fraction(3, 20) < Fraction(1, 2), "[B] 3/20 < 1/2")

    roundings = 0
    for L in range(3, 10):
        for u in reads(L):
            for x in range(1, L):
                for b in (1, 2, 3, 5):
                    part = split(axset(L, x), b)
                    sums = [sum(ftrip(u, x, a) for a in J) for J in part]
                    for J, k in zip(part, sums):
                        jsz = len(J)
                        XJ = Fraction(k, jsz)
                        eta = Fraction(3, 20 * b)
                        for delta in (-eta, Fraction(0), eta):
                            xt = XJ + delta
                            ck(abs(jsz * xt - k) <= Fraction(3, 20),
                               "[B] rounding margin")
                            ck(round(jsz * xt) == k, "[B] exact rounding")
                            roundings += 1

    # Theta(B0 * n0) factor: n0 = ceil(10^7 b^2 L (u+ln L)).  ln is not
    # exact, so the exact arithmetic is checked for a rational surrogate q,
    # and the ln bracket for L = 2^k is certified by 1/2 < ln 2 < 7/10.
    factors = 0
    for b in (1, 2, 5, 13):
        for uconf in (3, 4, 8):
            for k in (13, 20, 30):
                L = 1 << k
                for q in (Fraction(1, 1), Fraction(7 * k, 10), Fraction(k, 2)):
                    n0 = -(-(10 ** 7 * b * b * L * (uconf + q)) // 1)
                    ck(n0 >= 10 ** 7 * b * b * L * (uconf + q), "[B] n0 ceiling lower")
                    ck(n0 < 10 ** 7 * b * b * L * (uconf + q) + 1, "[B] n0 ceiling upper")
                    ck(2000 * n0 >= 2000 * 10 ** 7 * b * b * L * (uconf + q),
                       "[B] B0 n0 lower")
                    ck(2000 * n0 <= 2000 * (10 ** 7 * b * b * L * (uconf + q) + 1),
                       "[B] B0 n0 upper")
                    factors += 1
                lo, hi = ln2_bounds()
                ck(Fraction(1, 2) < lo, "[B] ln 2 > 1/2 (exact series)")
                ck(hi < Fraction(7, 10), "[B] ln 2 < 7/10 (exact series)")
                ck(k * lo < k * hi, "[B] ln L bracket for L = 2^k")
    print(f"[B] rounding OK ({roundings} exact Fraction checks); "
          f"Theta(B0 n0) factor arithmetic OK ({factors} surrogate checks)")


# ---------------------------------------------------------------- [C]

def mcount(L, b):
    return (L + b - 3) // b  # ceil((L-2)/b), L >= 2


def check_mconst():
    for L in range(2, 500):
        for b in (1, 2, 3, 5, 7, 11, 100):
            M = mcount(L, b)
            ck(M == len(split(axset(L, min(10, L - 1)), b)), "[C] M formula")
            for K in (1, 2, 3, 4, 10):
                ck((M <= K) == (L <= K * b + 2), "[C] M<=K iff L<=Kb+2")

    bad = []
    for K in (1, 2, 3):
        for b in (2, 3, 5):
            for L in range(2, (K + 1) * b + 1):
                M = mcount(L, b)
                if M > K:
                    bad.append((K, b, L, M))
                    ck((M + 1) * L > (K + 1) * L,
                       "[C] note range: cost exceeds (K+1)L")
    ck(bool(bad), "[C] counterexample to L<=(K+1)b => M<=K")

    for K in (1, 2, 3, 4, 10):
        for b in (1, 2, 3, 5, 7):
            for L in range(2, (K + 1) * b + 1):
                ck(mcount(L, b) <= K + 1, "[C] M <= K+1 on L <= (K+1)b")
                ck((mcount(L, b) + 1) * L <= (K + 2) * L,
                   "[C] cost <= (K+2)L on L <= (K+1)b")

    b = 2
    for k in (10, 20, 30):
        L = 1 << k
        M = mcount(L, b)
        ck((M + 1) * L >= L * L // b, "[C] per-read cost grows like L^2/b")
        ck(M + 1 > k, "[C] constant grows with L/b")

    print(f"[C] M-CONST count OK; range counterexample {bad[0]}; "
          f"M<=K iff L<=Kb+2; constant grows with L/b")


# ---------------------------------------------------------------- [D]

def check_blocksum():
    for L in range(5001, 5040):
        for b in (1, 2, 3, 7, 100, 2500, 4999, 5000):
            M = mcount(L, b)
            ck(M == (L - 2 + b - 1) // b, "[D] M definition")
            ck(M <= L - 2, "[D] M <= L-2")
            ck(mcount(L, 1) == L - 2, "[D] b=1 gives M=L-2")
            for K in (1, 2, 3, 10):
                ck((M <= K) == (b * K >= L - 2), "[D] M=O(1) iff b>=(L-2)/K")

    L = 1 << 20
    logL = L.bit_length() - 1
    # both O(ML) and O(L log L) are upper bounds; neither is a lower bound
    for b in (2, 3, 10):
        M = mcount(L, b)
        ck(M * L > L * logL, "[D] O(ML) is worse than FFT here (not a lower bound)")
    for b in (L // 2, L - 1):
        M = mcount(L, b)
        ck(M * L < L * logL, "[D] O(ML) is better than FFT here (FFT not a lower bound)")
    for b in (2, 1000, L - 1):
        M = mcount(L, b)
        ck(M >= 1, "[D] output nonempty")
        ck(M * L >= L, "[D] O(ML) upper bound at least L")
        ck(L * logL >= L, "[D] FFT upper bound at least L")
    print("[D] BLOCK-SUM facts OK; the 'bracket' is two upper bounds, no lower bound")


# ---------------------------------------------------------------- [E]

def check_partition():
    for L in range(3, 80):
        for x in range(1, L):
            A = axset(L, x)
            ck(len(A) == L - 2, "[E] |A_x| = L-2")
            for b in (1, 2, 3, 5, 7, 11):
                for larger_first in (True, False):
                    part = split(A, b, larger_first)
                    ck(len(part) == mcount(L, b), "[E] class count")
                    ck([a for J in part for a in J] == A, "[E] cover in order")
                    sizes = [len(J) for J in part]
                    ck(max(sizes) <= b, "[E] b_max <= b")
                    ck(max(sizes) - min(sizes) <= 1, "[E] balanced")
                    if max(sizes) >= 2:
                        ck(min(sizes) >= Fraction(max(sizes), 2),
                           "[E] b_min >= b_max/2")
                    hole = (L - x) % L
                    ck(sum(1 for J in part if J[0] <= hole <= J[-1]) <= 1,
                       "[E] at most one class meets the hole")

    for b in (1, 2, 5, 10 ** 3):
        for uconf in (3, 4, 17):
            L = 5001
            n0 = 10 ** 7 * b * b * L * (uconf + 1)
            ck(n0 >= 10 ** 7 * b * b * L * (uconf + 1), "[E] n0 shape")
            ck(Fraction(3, 20 * b) * b == Fraction(3, 20), "[E] eta*b = 3/20")
    print("[E] partition facts (both placements) and branch-scale constants OK")


# ---------------------------------------------------------------- [F]

def check_word_ram():
    for L in range(3, 10):
        for u in reads(L, exhaustive_to=6):
            for x in range(1, L):
                for q in range(0, 3 * L):
                    ck(qext(u, q) <= 3 * L, "[F] Q <= 3L")
                for s in range(0, x + L + 1):
                    ck(gpref(u, x, s) <= 3 * L * L, "[F] G <= 3L^2")
                    ck(rcorr(u, x, s) <= L, "[F] R <= L")
    for L in range(5001, 5010):
        for b in (1, 2, 3, 100):
            ck(mcount(L, b) <= L, "[F] output M <= L values")
            ck(mcount(L, b).bit_length() <= L.bit_length(), "[F] M fits O(log L) bits")
    print("[F] word-RAM magnitudes OK (Q<=3L, G<=3L^2, R<=L, M<=L)")


def main():
    check_boundary()
    check_sandwich()
    check_mconst()
    check_blocksum()
    check_partition()
    check_word_ram()
    print(f"ALL PASS: {CHECKS} exact checks")


if __name__ == "__main__":
    main()
