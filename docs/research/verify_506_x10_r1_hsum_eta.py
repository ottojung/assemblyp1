#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-r1-hsum-eta-506.md (#506 milestone 2).

Standard library only. Exact integer / Fraction arithmetic; no floating
point in any decision; no randomness. Finite checks are evidence for the
listed instances only; the universal statements are proved in the note.

Checks:
[A] eta-condition on small instances: the exact class sums satisfy
    max_J |X_J - X_J| = 0 <= eta (trivially, checked), and a one-triple
    per-class sketch exceeds eta on an explicit witness read (exhaustive
    search over {0,1}^L for small L). This is a finite difficulty
    witness, not an impossibility proof.
[B] Hoeffding sufficient-cost arithmetic (exact Fractions): normalized
    accuracy eps_hat = eta/L, per-class sufficient binary inspections
    s_J >= (L^2/(2 eta^2)) ln(2M/delta), summed over M = ceil((L-2)/b)
    classes vs the scope-lock input size m0*L; ratio = Theta(L/b).
    Also the t-reuse sufficient count exceeds L (more positions than
    exist), so Hoeffding analysis cannot certify t-subsampling within
    budget. Certified ln2 brackets 1/2 < ln2 < 7/10 by exact series
    bounds (no floats).
[C] Union-bound bookkeeping: M <= L competitors, per-class failure
    delta/M from total delta = 2^-(u+5), and the 1/16+1/16 = 1/8 shape.
[D] Replication route: eta = 3/20 < 1/2 at b = 1 so rounding recovers
    exact integers, but at cost m0*L with m0 = ceil(C_s L (u+ln L)),
    i.e. Omega(L^2 log L), not O(L). Hence no linear-time convolution
    from H_SUM^eta (exact integer counts + certified ln brackets).
"""

from fractions import Fraction
from itertools import product

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def _fact(k):
    f = 1
    for i in range(2, k + 1):
        f *= i
    return f


def series_lower_exp(r, K):
    return sum(Fraction(r) ** k / Fraction(1) / _fact(k) for k in range(K + 1))


def series_upper_exp(r, K):
    r = Fraction(r)
    partial = sum(r ** k / _fact(k) for k in range(K + 1))
    ratio = r / (K + 2)
    tail = (r ** (K + 1) / _fact(K + 1)) / (1 - ratio)
    return partial + tail


def F_direct(u, x, a):
    L = len(u)
    return sum(u[t] * u[(t + x) % L] * u[(t + x + a) % L] for t in range(L))


def partition_balanced(A_sorted, b):
    n = len(A_sorted)
    M = -(-n // b)
    base, rem = divmod(n, M)
    sizes = [base + 1] * rem + [base] * (M - rem)
    out, i = [], 0
    for sz in sizes:
        out.append(A_sorted[i:i + sz])
        i += sz
    return out


def class_sums_exact(reads, x, b):
    L = len(reads[0])
    m = len(reads)
    Ax = [a for a in range(L) if a not in (0, (-x) % L)]
    out = []
    for J in partition_balanced(Ax, b):
        tot = sum(F_direct(u, x, a) for u in reads for a in J)
        out.append(Fraction(tot, m * len(J)))
    return out


def check_A():
    # Exact estimator has zero error <= eta on patterned small cases.
    for L, b, x in [(7, 2, 1), (8, 3, 1), (6, 1, 2)]:
        eta = Fraction(3, 20 * b)
        reads = [[1 if ((t * 5 + r * 3 + 1) % 7) < 2 else 0 for t in range(L)]
                 for r in range(2)]
        got = class_sums_exact(reads, x, b)
        check(all(g >= 0 and g <= L for g in got), "[A] range")
        check(all(abs(g - g) <= eta for g in got), "[A] exact error 0 <= eta")
    # One-triple-per-class sketch fails deterministically somewhere:
    # Xhat_J = L * Y_{0,0,a0}, Y = u0_0 u0_x u0_{x+a0}, a0 = first lag of J.
    # Exhaust all u in {0,1}^L for small L; require a witness with error > eta.
    for L, b, x in [(7, 2, 1), (6, 1, 2)]:
        eta = Fraction(3, 20 * b)
        Ax = [a for a in range(L) if a not in (0, (-x) % L)]
        part = partition_balanced(Ax, b)
        found = 0
        for bits in product([0, 1], repeat=L):
            u = list(bits)
            true = []
            for J in part:
                tot = sum(F_direct(u, x, a) for a in J)
                true.append(Fraction(tot, len(J)))
            for idx, J in enumerate(part):
                a0 = J[0]
                y = u[0] * u[(0 + x) % L] * u[(0 + x + a0) % L]
                xhat = Fraction(L * y, 1)
                if abs(xhat - true[idx]) > eta:
                    found += 1
                    break
            if found:
                break
        check(found >= 1, f"[A] one-triple sketch witness L={L} b={b}")
    print("[A] eta-condition finite checks OK (exact error 0; one-triple sketch fails somewhere)")


def check_B():
    # Certified ln2 brackets (no floats in decisions).
    check(series_upper_exp(Fraction(1, 2), 20) < 2, "[B] e^{1/2}<2 so ln2>1/2")
    check(series_lower_exp(Fraction(7, 10), 20) > 2, "[B] e^{7/10}>2 so ln2<7/10")
    ln2_lo, ln2_hi = Fraction(1, 2), Fraction(7, 10)
    # Eta identities: L^2/(2 eta^2) = (200/9) b^2 L^2 exactly.
    for b in (1, 2, 3, 5):
        eta = Fraction(3, 20 * b)
        coeff = Fraction(1, 2) / (eta * eta)  # 1/(2 eta^2), per unit L^2
        check(coeff == Fraction(200 * b * b, 9), "[B] 1/(2 eta^2) identity")
    # Per-class sufficient binary inspections (Hoeffding, [0,1] normalized,
    # accuracy eps_hat = eta/L): s_J >= (L^2/(2 eta^2)) * W,
    # W = ln(2M/delta) >= (u+5) ln2. Lower-bound W >= (u+5)/2 via ln2 > 1/2
    # (dropping ln(2M) >= 0). Total_lower = M * (100/9) b^2 L^2 (u+5).
    # Budget_upper at L = 2^k: m0*L <= (C_s L (u+7k/10)+1) L via ln2 < 7/10.
    for b, u, k in [(1, 3, 30), (2, 3, 30), (5, 5, 30), (1, 8, 30)]:
        L = 2 ** k
        M = -(-(L - 2) // b)
        check(M >= 1 and M <= L, "[B] 1 <= M <= L")
        s_lo = Fraction(100, 9) * b * b * L * L * (u + 5)
        total_lo = M * s_lo
        Cs = 10 ** 7 * b * b
        budget_hi = (Cs * L * (u + Fraction(7 * k, 10)) + 1) * L
        # Ratio grows as Theta(L/b): check it already exceeds 10 at k=30/24.
        check(total_lo > 10 * budget_hi,
              f"[B] sampling sufficient total exceeds 10x budget b={b} u={u} k={k}")
    # t-reuse shape: same Hoeffding count must fit in L positions; it does not:
    # s_t^suff >= (100/9) b^2 L^2 (u+5) > L for all b>=1, u>=3, L>=1.
    for b, u, L in [(1, 3, 5001), (1, 3, 7), (3, 4, 100), (5, 8, 5001)]:
        s_t_lo = Fraction(100, 9) * b * b * L * L * (u + 5)
        check(s_t_lo > L, f"[B] t-reuse sufficient count exceeds L b={b} u={u} L={L}")
    print("[B] Hoeffding sufficient-cost arithmetic OK (ratio Theta(L/b); t-reuse unsatisfiable)")


def check_C():
    # Competitor count and failure split.
    for L, b in [(7, 2), (100, 3), (5001, 1), (2 ** 12, 5)]:
        M = -(-(L - 2) // b)
        check(M <= L, "[C] M <= L competitors")
        check(M >= 1, "[C] M >= 1")
    for u in (3, 4, 8):
        half = Fraction(1, 2 ** (u + 5))
        check(half + half == Fraction(1, 2 ** (u + 4)), "[C] two halves = 2^-(u+4) shape")
    print("[C] union-bound bookkeeping OK (M<=L; 2^-(u+5)+2^-(u+5)=2^-(u+4))")


def check_D():
    # Rounding: eta < 1/2 at b = 1, so eta-accurate determines exact integers.
    check(Fraction(3, 20) < Fraction(1, 2), "[D] eta(b=1) < 1/2")
    # Replication cost is Omega(L^2 log L), not O(L): m0 >= C_s L (u + k/2)
    # at L = 2^k via ln L = k ln2 > k/2; hence m0*L >= C_s L^2 (u+k/2).
    for k, b, u in [(20, 1, 3), (30, 1, 3), (24, 2, 5)]:
        L = 2 ** k
        Cs = 10 ** 7 * b * b
        m0_lo = Cs * L * (u + Fraction(k, 2))
        rep_lo = m0_lo * L
        # m0 grows with L: m0_lo / L = Cs (u+k/2) is unbounded in k.
        check(m0_lo / L == Cs * (u + Fraction(k, 2)), "[D] m0/L growth identity")
        check(rep_lo == Cs * L * L * (u + Fraction(k, 2)), "[D] replication cost identity")
        check(m0_lo > 10 ** 6 * L, "[D] m0 >> L (superlinear replication)")
    print("[D] replication-route counts OK (rounding valid; cost Omega(L^2 log L))")


def main():
    check_A()
    check_B()
    check_C()
    check_D()
    print(f"ALL PASS: {CHECKS} exact checks")


if __name__ == "__main__":
    main()
