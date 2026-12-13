#!/usr/bin/env python3
"""Exact checks of every numeric constant used by the Lean repair of the
random half of the length guard (#506, exactly epsilon = 1/20).

Standard library and fractions.Fraction only.  No randomness, no floating
point in any decision.  This checks the arithmetic of the Lean module
AssemblyP1/Noisy5BLGuardRandomRepair.lean against the constants of the
audited note docs/research/full-read-bl-guard-repair-506.md; it is not a
substitute for the kernel proofs.
"""

from fractions import Fraction as F

CHECKS = 0


def ok(name, cond):
    global CHECKS
    if not cond:
        raise SystemExit(f"[FAIL] {name}")
    CHECKS += 1
    print(f"[ok] {name}")


def main():
    # --- channel and eigenvalue constants ---
    lam = F(14, 15)
    ok("lambda = 14/15 and lambda^2 = 196/225", lam ** 2 == F(196, 225))
    ok("K(a,a)+3K(a,b) = 19/20+3/60 = 1", F(19, 20) + 3 * F(1, 60) == 1)

    # --- one-letter conditional moments ---
    ok("b(1-b) at b=1/60 is 59/3600", F(1, 60) * (1 - F(1, 60)) == F(59, 3600))
    ok("b(1-b) at b=19/20 is 19/400", F(19, 20) * (1 - F(19, 20)) == F(19, 400))
    ok("19/400 - 59/3600 = 112/3600", F(19, 400) - F(59, 3600) == F(112, 3600))
    for L in range(0, 41):
        for C in range(0, L + 1):
            lhs = (L - C) * F(59, 3600) + C * F(19, 400)
            rhs = F(59 * L, 3600) + F(112 * C, 3600)
            if lhs != rhs:
                raise SystemExit(f"[FAIL] diagonal sum at L={L}, C={C}")
    ok("(L-C)59/3600 + C 19/400 = 59L/3600 + 112C/3600 (L<=40)", True)

    # --- the exact variance identity, summed over four letters ---
    ok("4*59/3600 + 112/3600 = 29/300", 4 * F(59, 3600) + F(112, 3600) == F(29, 300))
    ok("59/3600 + 112/3600 + (196/225)(1/4) = 955/3600",
       F(59, 3600) + F(112, 3600) + F(196, 225) * F(1, 4) == F(955, 3600))
    ok("171/3600 + (196/225)(1/4) = 955/3600",
       F(171, 3600) + F(196, 225) * F(1, 4) == F(955, 3600))
    ok("955/3600 <= 27/100", F(955, 3600) <= F(27, 100))

    # --- Theta and Lemma VE items 1-2 ---
    c_theta = F(29, 300) + F(49, 450)
    ok("Theta - 49L/450 = 29L/300 (coefficient)",
       c_theta - F(49, 450) == F(29, 300))
    ok("29L/300 + (196/225)(L/4) = Theta + 49L/450 (coefficients)",
       F(29, 300) + F(196, 225) * F(1, 4) == c_theta + F(49, 450))
    for u in range(1, 20):
        ok_bits = F(1, 2) ** (u + 2) == F(1, 2 ** (u + 2))
        if not ok_bits:
            raise SystemExit("[FAIL] (1/2)^(u+2)")
    ok("(1/2)^(u+2) = 2^{-(u+2)} for u<20", True)

    # --- bounded differences and the exponent ---
    for n in range(2, 101):
        if not (F(1, n - 1) <= F(2, n)):
            raise SystemExit(f"[FAIL] 1/(n-1) <= 2/n at n={n}")
        for L in range(1, 31):
            total = 4 * (2 * L * L + (n - 1) * F(2 * L * L, n))
            if not (total <= 16 * L * L):
                raise SystemExit(f"[FAIL] bounded-difference sum at n={n}, L={L}")
    ok("1/(n-1) <= 2/n and the bounded-difference sum <= 16L^2 (n<=100, L<=30)", True)
    ok("2*(49/450)^2/32^2 = 2401/103680000",
       2 * F(49, 450) ** 2 / F(32) ** 2 == F(2401, 103680000))

    # --- the threshold gives the claimed exponent ---
    C = F(2 ** 200 * 2401, 103680000 * 52500)
    ok("2^200*2401/(103680000*52500) >= 7/12 (so 2C >= 7/6)", 2 * C >= F(7, 6))
    ok("(5/3)(7/10) = 7/6", F(5, 3) * F(7, 10) == F(7, 6))
    for u in range(3, 200):
        if not (u + 2 <= F(5, 3) * u):
            raise SystemExit(f"[FAIL] u+2 <= (5/3)u at u={u}")
    ok("u+2 <= (5/3)u for 3 <= u < 200", True)
    # Mathlib's log_two_lt_d9 encoded exactly: log 2 < 0.6931471808 < 7/10.
    ok("log 2 < 6931471808/10^10 < 7/10",
       F(6931471808, 10 ** 10) < F(7, 10))
    for u in range(3, 60):
        for L in range(2, 30):
            n_real = F(2 ** 200 * L ** 3 * u, 52500)
            exponent = F(2401, 103680000) * n_real / (L * L)
            if not exponent >= (u + 2) * F(7, 10):
                raise SystemExit(f"[FAIL] exponent at u={u}, L={L}")
    ok("2401 n/(103680000 L^2) >= (u+2) 7/10 at n = 2^200 L^3 u/52500 (u<60, L<30)", True)

    # --- accept side (Lemma VE item 4): U_tail and U_accept_correct ---
    t_coef = F(49, 900)
    ok("Theta = 29L/300 + 2t with t = 49L/900",
       F(29, 300) + 2 * t_coef == F(29, 300) + F(49, 450))
    ok("(2t + 29L/300)/n < t/2 at n = 8",
       (2 * t_coef + F(29, 300)) / 8 < t_coef / 2)
    for L in range(1, 101):
        if F(L) * (4 * L) ** 2 / 4 != 4 * L ** 3:
            raise SystemExit(f"[FAIL] L(4L)^2/4 = 4L^3 at L={L}")
        if F(L) * L ** 2 / 4 != F(L ** 3, 4):
            raise SystemExit(f"[FAIL] L L^2/4 = L^3/4 at L={L}")
    ok("L(4L)^2/4 = 4L^3 and L L^2/4 = L^3/4 (L <= 100)", True)
    A1 = F(2401, 1440000 * (8 + F(49, 1800)))
    A2 = F(2401, 5760000 * (F(1, 2) + F(49, 3600)))
    ok("2^29 A1 >= 2 and 2^29 A2 >= 2", 2 ** 29 * A1 >= 2 and 2 ** 29 * A2 >= 2)
    for u in range(3, 200):
        if not 2 ** 29 * A1 * u >= (u + 3) * F(7, 10):
            raise SystemExit(f"[FAIL] A1 exponent at u={u}")
        if not 2 ** 29 * A2 * u >= (u + 3) * F(7, 10):
            raise SystemExit(f"[FAIL] A2 exponent at u={u}")
    ok("2^29 A u >= (u+3) 7/10 for both A (3 <= u < 200; ln L >= 0, ln 2 < 7/10)", True)
    for u in range(3, 200):
        if F(1, 2) ** (u + 3) + F(1, 2) ** (u + 3) != F(1, 2) ** (u + 2):
            raise SystemExit(f"[FAIL] two tails at u={u}")
        if not F(1, 2) ** (u + 2) <= F(1, 2) ** u:
            raise SystemExit(f"[FAIL] accept complement at u={u}")
    ok("2(1/2)^(u+3) = (1/2)^(u+2) <= (1/2)^u (3 <= u < 200)", True)

    # --- exact instance of the note's kernel-checked counterexample ---
    L, h, count_a = 18, 27, 13
    window_counts = [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 4, 4, 4, 4, 5, 6, 7, 8, 9,
                     10, 11, 12, 13, 13, 13, 13, 13]
    ok("A^13 C^14: 27 window counts and sum = L*13",
       len(window_counts) == h and sum(window_counts) == L * count_a)
    mean = F(sum(window_counts), h)
    var = F(sum(x * x for x in window_counts), h) - mean ** 2
    ok("Var_t(C_A) = 34/3", var == F(34, 3))
    ok("D = 2 Var_t(C_A) = 68/3 > L/4 = 9/2", 2 * var == F(68, 3) and 2 * var > F(L, 4))
    ok("(196/225) Var_t(C_A) = 6664/675 > 243/50", F(196, 225) * var == F(6664, 675)
       and F(6664, 675) > F(243, 50))

    print(f"OK: all {CHECKS} guard-random repair checks passed")


if __name__ == "__main__":
    main()
