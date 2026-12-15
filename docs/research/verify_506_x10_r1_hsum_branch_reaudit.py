#!/usr/bin/env python3
"""Independent re-audit checker for docs/research/x10-r1-hsum-branch-506.md.

Issue #506, milestone 2, exactly eps = 1/20.  Written from the definitions in
the note and the scope lock; shares no code with
verify_506_x10_r1_hsum_branch.py or verify_506_x10_r1_hsum_branch_audit.py.
Exact integers and fractions.Fraction only; no floating point in any decision;
no randomness.  Finite instances are evidence for those instances only.

Sections
[A] Theorem BOUNDARY: (i)-(iii); the hole correction both when the hole lies
    inside a class and when it lies strictly between two classes; the
    class-boundary count (M+1 vs M+2); R periodicity; the exact defect
    G(s+L)-G(s); G <= 3L^2 on the used range; R <= L; the G > 2L^2 witness.
[B] Theorem M-CONST: M = ceil((L-2)/b); M <= K iff L <= Kb+2;
    M <= K+1 on L <= (K+1)b; counterexamples to M <= K on L <= (K+1)b;
    (M+1)L <= (K+1)L when M <= K.
[C] Theorem SANDWICH: |J| eta <= 3/20 < 1/2 and exact rounding recovery.
[D] BLOCK-SUM(b): counts and the two upper bounds in opposite regimes.
[E] Partition facts for both balanced placements.
[F] Word-RAM magnitudes and bit sizes.
"""

from fractions import Fraction
from itertools import product


COUNT = 0


def check(cond, msg):
    global COUNT
    COUNT += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- definitions

def lag_set(L, x):
    """A_x = Z_L \\ {0, -x}, increasing."""
    return [a for a in range(1, L) if a != (L - x) % L]


def v_word(u, x):
    L = len(u)
    return [u[t] * u[(t + x) % L] for t in range(L)]


def prefix_Q(u, qmax):
    """Q(q) = sum_{i<q} u_{i mod L}, q >= 0 (exact integers)."""
    L = len(u)
    Q = [0] * (qmax + 1)
    for q in range(1, qmax + 1):
        Q[q] = Q[q - 1] + u[(q - 1) % L]
    return Q


def G(u, x, s, Q):
    v = v_word(u, x)
    return sum(v[t] * Q[t + s] for t in range(len(u)))


def R(u, x, s):
    L = len(u)
    v = v_word(u, x)
    return sum(v[t] * u[(t + s) % L] for t in range(L))


def F(u, x, a):
    L = len(u)
    return sum(1 for t in range(L)
               if u[t] and u[(t + x) % L] and u[(t + x + a) % L])


def partition(L, x, b, larger_first):
    """Balanced consecutive partition of A_x in increasing lag order.

    Returns (classes, hole).  Sizes differ by at most one; M = ceil((L-2)/b).
    """
    A = lag_set(L, x)
    n = len(A)
    M = (n + b - 1) // b
    base, extra = divmod(n, M)
    sizes = [base + 1] * extra + [base] * (M - extra)
    if not larger_first:
        sizes.reverse()
    out, i = [], 0
    for s in sizes:
        out.append(A[i:i + s])
        i += s
    return out, (L - x) % L


# ---------------------------------------------------------------------- [A]

def section_A():
    patterns = {}
    for L in range(3, 8):
        patterns[L] = list(product([0, 1], repeat=L))
    for L in range(8, 11):
        ones = tuple([1] * L)
        alt = tuple(i % 2 for i in range(L))
        block = tuple(1 if (i * i) % 3 else 0 for i in range(L))
        patterns[L] = [ones, alt, block, tuple(reversed(block))]

    hole_inside = 0
    hole_between = 0
    boundary_shared = 0
    for L, reads in patterns.items():
        for u in reads:
            u = list(u)
            for x in range(1, L):
                sv = sum(v_word(u, x))
                su = sum(u)
                Q = prefix_Q(u, 4 * L + 2)
                R0 = R(u, x, 0)
                # (i) and periodicity/defect
                for s in range(0, 2 * L):
                    check(R(u, x, s) == G(u, x, s + 1, Q) - G(u, x, s, Q),
                          f"[A] (i) L={L} x={x} s={s}")
                    check(R(u, x, s + L) == R(u, x, s),
                          f"[A] R periodic L={L} x={x} s={s}")
                    check(G(u, x, s + L, Q) - G(u, x, s, Q) == su * sv,
                          f"[A] G defect L={L} x={x} s={s}")
                    check(R(u, x, s) <= L, f"[A] R<=L L={L}")
                for s in range(0, x + L + 1):
                    check(G(u, x, s, Q) <= 3 * L * L,
                          f"[A] G<=3L^2 L={L} x={x} s={s}")
                for b in (1, 2, 3, 5, L):
                    for larger_first in (True, False):
                        classes, hole = partition(L, x, b, larger_first)
                        M = len(classes)
                        starts = [x + J[0] for J in classes]
                        ends = [x + J[-1] + 1 for J in classes]
                        # (ii)-(iii) and the hole correction
                        for J in classes:
                            a1, ak = J[0], J[-1]
                            S = sum(F(u, x, a) for a in J)
                            check(S == sum(R(u, x, x + a) for a in J),
                                  f"[A] (iii) L={L} x={x} b={b}")
                            corr = 1 if a1 <= hole <= ak else 0
                            check(S == G(u, x, x + ak + 1, Q)
                                  - G(u, x, x + a1, Q) - corr * R0,
                                  f"[A] (ii) L={L} x={x} b={b}")
                            hole_inside += corr
                        # boundary count: distinct arguments used by (ii)
                        args = set(starts) | set(ends)
                        between = any(classes[j][-1] < hole < classes[j + 1][0]
                                      for j in range(M - 1))
                        hole_between += 1 if between else 0
                        check(len(args) == M + 1 + (1 if between else 0),
                              f"[A] boundary count L={L} x={x} b={b}")
                        if between:
                            j = next(j for j in range(M - 1)
                                     if classes[j][-1] < hole < classes[j + 1][0])
                            # the audit's list x+f_1, x+l_j+1 misses x+f_{j+1}
                            check(x + classes[j + 1][0] not in
                                  ({x + classes[0][0]}
                                   | set(x + J[-1] + 1 for J in classes)),
                                  f"[A] M+1 list misses a start L={L}")
                            check(G(u, x, x + classes[j + 1][0], Q)
                                  == G(u, x, x + classes[j][-1] + 1, Q) + R0,
                                  f"[A] bridged by R(0) L={L} x={x}")
                        else:
                            boundary_shared += 1
    # the witness G > 2L^2 given in the audit (L=4, u=1111, x=3, s=7)
    u = [1, 1, 1, 1]
    Q = prefix_Q(u, 3 * 4 + 2)
    check(G(u, 3, 7, Q) == 34 and 34 > 2 * 16,
          "[A] G > 2L^2 witness")
    # the defect witness L=4, u=1111, x=1: G(0)=6, G(4)=22, defect 16
    check(G(u, 1, 0, Q) == 6 and G(u, 1, 4, Q) == 22 and 22 - 6 == 4 * 4,
          "[A] G defect witness")
    # concrete between-hole instance: L=8, x=3, b=2, u=11111111
    classes, hole = partition(8, 3, 2, True)
    check([tuple(J) for J in classes] == [(1, 2), (3, 4), (6, 7)],
          "[A] between example classes")
    check(hole == 5 and classes[1][-1] < hole < classes[2][0],
          "[A] between example hole")
    u = [1] * 8
    Q = prefix_Q(u, 4 * 8 + 2)
    R0 = R(u, 3, 0)
    listed = {3 + classes[0][0]} | {3 + J[-1] + 1 for J in classes}
    check(3 + classes[2][0] == 9 and 9 not in listed,
          "[A] between example: x+f_3 is not listed")
    check(G(u, 3, 9, Q) == G(u, 3, 8, Q) + R0,
          "[A] between example: G(9) = G(8) + R(0)")
    print(f"[A] BOUNDARY OK; hole-inside corrections {hole_inside}; "
          f"hole-between instances {hole_between}; shared-boundary instances "
          f"{boundary_shared}")


# ---------------------------------------------------------------------- [B]

def section_B():
    bad = []
    for L in range(2, 101):
        for b in range(1, L + 5):
            M = (L - 2 + b - 1) // b
            check(M == -(-(L - 2) // b), f"[B] M formula L={L} b={b}")
            for K in range(1, L + 3):
                check((M <= K) == (L <= K * b + 2),
                      f"[B] range equivalence L={L} b={b} K={K}")
                check((M <= K) == (b * K >= L - 2),
                      f"[B] b >= (L-2)/K L={L} b={b} K={K}")
                if L <= (K + 1) * b:
                    check(M <= K + 1,
                          f"[B] M<=K+1 on (K+1)b L={L} b={b} K={K}")
                    check((M + 1) * L <= (K + 2) * L,
                          f"[B] cost (K+2)L L={L} b={b} K={K}")
                if M <= K:
                    check((M + 1) * L <= (K + 1) * L,
                          f"[B] cost (K+1)L L={L} b={b} K={K}")
                if L <= (K + 1) * b and M > K:
                    bad.append((K, b, L, M))
    # the audit's counterexamples
    check((1, 3, 6, 2) in bad, "[B] counterexample K=1,b=3,L=6")
    check((1, 5, 10, 2) in bad, "[B] counterexample K=1,b=5,L=10")
    # the exact range with M <= K is never wider than L <= Kb+2
    for (K, b, L, M) in bad:
        check(L > K * b + 2, f"[B] counterexample outside exact range")
    print(f"[B] M-CONST OK; {len(bad)} counterexamples to "
          f"'L<=(K+1)b => M<=K' with L<=100; first {bad[0]}")


# ---------------------------------------------------------------------- [C]

def section_C():
    for b in range(1, 201):
        for s in range(1, b + 1):
            check(Fraction(s * 3, 20 * b) <= Fraction(3, 20),
                  f"[C] |J| eta <= 3/20 b={b} s={s}")
            check(Fraction(3, 20) < Fraction(1, 2), "[C] 3/20 < 1/2")
    for b in range(1, 31):
        eta = Fraction(3, 20 * b)
        for s in range(1, b + 1):
            for k in range(0, 4 * b + 2):
                for eps in (eta, -eta):
                    # X~ = k/s + eps, so |J| X~ = k + s*eps
                    scaled = k + s * eps
                    check((scaled + Fraction(1, 2)).__floor__() == k,
                          f"[C] rounding b={b} s={s} k={k} eps={eps}")
    # n0 = ceil(C L (u+lambda)) is Theta(L (u+lambda)) for L(u+lambda) >= 1
    C = 10 ** 7
    for L in (2, 3, 5, 10, 100, 5000, 10 ** 6):
        for lam in (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(5, 2)):
            for u in (3, 5, 17):
                q = L * (u + lam)
                n0 = -(-(C * q) // 1)
                if q >= 1:
                    check(C * q <= n0 <= (C + 1) * q,
                          f"[C] n0 Theta L={L} lam={lam} u={u}")
    print("[C] SANDWICH rounding OK")


# ---------------------------------------------------------------------- [D]

def section_D():
    small_b = 0   # ML dominates L log2 L
    large_b = 0   # L log2 L dominates ML
    for L in range(2, 201):
        for b in range(1, L):
            M = -(-(L - 2) // b)
            check(0 <= M <= L - 1, f"[D] M range L={L} b={b}")
            if L >= 3:
                check(M >= 1, f"[D] M >= 1 L={L} b={b}")
            check(M * b >= L - 2, f"[D] output lower bound L={L} b={b}")
            # O(ML) = O(L^2/b) needs b <= L
            check(M * L <= L * L // b + L, f"[D] ML <= L^2/b+L L={L} b={b}")
            if M * L > L * L.bit_length():
                small_b += 1
            if L * L.bit_length() > M * L:
                large_b += 1
    check(small_b > 0 and large_b > 0, "[D] both regimes")
    # b = L//2: M = 2 or 3, ML < L log2 L for large L
    L = 200
    M = -(-(L - 2) // (L // 2))
    check(M == 2 and M * L < L * L.bit_length(), "[D] large-b regime")
    print(f"[D] BLOCK-SUM counts OK; ML > L log2 L in {small_b} cases, "
          f"ML < L log2 L in {large_b} cases")


# ---------------------------------------------------------------------- [E]

def section_E():
    for L in range(3, 33):
        for x in range(1, L):
            A = lag_set(L, x)
            check(len(A) == L - 2, f"[E] |A_x| L={L}")
            for b in range(1, L + 1):
                for larger_first in (True, False):
                    classes, hole = partition(L, x, b, larger_first)
                    flat = [a for J in classes for a in J]
                    check(flat == A, f"[E] cover L={L} x={x} b={b}")
                    sizes = [len(J) for J in classes]
                    check(max(sizes) <= b, f"[E] b_max<=b L={L}")
                    check(max(sizes) - min(sizes) <= 1, f"[E] balanced")
                    if max(sizes) >= 2:
                        check(min(sizes) >= max(sizes) // 2,
                              f"[E] b_min>=b_max/2 L={L}")
                    check(sum(1 for J in classes if J[0] <= hole <= J[-1]) <= 1,
                          f"[E] at most one class meets the hole")
                    for J in classes:
                        check(J == sorted(J), f"[E] increasing")
    print("[E] partition facts OK")


# ---------------------------------------------------------------------- [F]

def section_F():
    for L in range(3, 9):
        for u in product([0, 1], repeat=L):
            u = list(u)
            Q = prefix_Q(u, 3 * L)
            check(max(Q) <= 3 * L, f"[F] Q<=3L L={L}")
            sv = max(sum(v_word(u, x)) for x in range(1, L))
            check(sv <= L, f"[F] sum v <= L")
            for x in range(1, L):
                check(max(R(u, x, s) for s in range(L)) <= L, f"[F] R<=L")
    # 3L^2 is O(log L) bits, so a constant number of Theta(log(nL)) words
    for L in [2, 3, 4, 5, 9, 10, 10 ** 3, 10 ** 6]:
        check((3 * L * L).bit_length() <= 2 * L.bit_length() + 2,
              f"[F] G bits L={L}")
    print("[F] magnitudes OK")


# ---------------------------------------------------------------------- [G]

def section_G():
    """Replication accounting: m*Lambda grows quadratically in Lambda."""
    C = 10 ** 7
    for b in (1, 2, 5):
        for u in (3, 8):
            for Lam in (2, 3, 10, 1000, 10 ** 5):
                # n0 = ceil(C b^2 Lambda (u + ln Lambda)) >= C b^2 Lambda * u,
                # since ln Lambda >= 0 for Lambda >= 1 (no ln used).
                m = -(-(C * b * b * Lam * u) // 1)
                check(m * Lam >= C * b * b * Lam * Lam * u,
                      f"[G] m Lambda >= C b^2 Lambda^2 u b={b}")
    # A single call at Lambda = L/2 already has more input bits than the
    # generous bit-linear budget L log2 L, for b = 1, u = 3.
    hits = 0
    for L in (10 ** 2, 10 ** 3, 10 ** 4, 10 ** 6):
        Lam = L // 2
        m = -(-(10 ** 7 * 1 * Lam * 3) // 1)   # lower bound on n0
        check(m * Lam > L * L.bit_length(),
              f"[G] replication at Lambda = L/2 outside linear L={L}")
        hits += 1
    print(f"[G] replication accounting OK ({hits} superlinear instances)")


def main():
    section_A()
    section_B()
    section_C()
    section_D()
    section_E()
    section_F()
    section_G()
    print(f"ALL PASS: {COUNT} exact checks")


if __name__ == "__main__":
    main()
