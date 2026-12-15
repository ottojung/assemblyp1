#!/usr/bin/env python3
"""Finite arithmetic verifier for docs/research/lean-506-guard-q9-506.md.

Standard library only, exact integer arithmetic, no randomness.

Checks:
  [A] the proved Runs-cost formulas of AssemblyP1/Noisy5BLGuardRAM:
      innerCode = 16L+1, afterCode = 121, letterPass = 16(nL)+136n+13,
      uCode = 111, combined <= 256(nL)+64 for n>=2, L>=2 (grid + the
      extremal case L=2 checked symbolically in the note);
  [B] the (Q) charge correction: G_Q = 6u+25 groups; the old charge
      8u+8 is below G_Q exactly for u<=8, and 16u+64 >= G_Q for all u>=0;
  [C] a corrected whole-guard accounting (letter pass + (U') proved
      above; primitivity, (V)/(UM), (BND), (Q), (S) at corrected
      charges) stays <= 2048(nL)+L+1024 under the gate consequences
      L<=n and u<=n, on a grid including the gate boundary shapes;
  [D] the word-fit exponent pattern Pw^k < 2^(16W) for k<16 (exponent
      comparison kW < 16W for W>=1), and the concrete thresholds
      2^28, 2^29, 10^5, 10^6, 10^7, 180, 37 below 2^(16W) for W>=35.
"""
import sys


def letter_cost(n, L):
    return 16 * (n * L) + 136 * n + 13


def combined_cost(n, L):
    return 1 + letter_cost(n, L) + 111


def corrected_total(n, L, u):
    # proved part
    total = combined_cost(n, L)
    # primitivity trial division: L^2 + 2L + 4
    total += L * L + 2 * L + 4
    # (V) + (UM) comparisons and accumulators: 8(nL) allowance
    total += 8 * (n * L) + 8
    # (BND) honest charge: per read/coordinate loads and multiplications
    total += 64 * (n * L) + 64 * (L * L) + 64
    # (Q) corrected charge
    total += 16 * u + 64
    # (S) only for L<=17
    if L <= 17:
        total += 200 * (n * L) + 4
    total += 8 + L
    return total


def main():
    ok = True

    # [A] per-iteration: innerCode cost 16L+1 (body 15, dispatch 1)
    for L in range(0, 200):
        inner = L * (1 + (2 * 7 + 1)) + 1
        assert inner == 16 * L + 1, L
    # afterCode: 4 iterations of body 2*14+1=29 plus final done test
    assert 4 * (1 + (2 * 14 + 1)) + 1 == 121
    # uCode: block(3)=7, loop 4*(1+(2*8+1))+1=73, block(14)=29, seq overheads
    assert 1 + 7 + (1 + 73 + 29) == 111
    for n in range(2, 300):
        for L in range(2, 80):
            assert letter_cost(n, L) == 16 * (n * L) + 136 * n + 13
            assert combined_cost(n, L) <= 256 * (n * L) + 64, (n, L)
    print("[A] Runs-cost formulas and <= 256*(nL)+64 on grid: OK")

    # [B]
    for u in range(0, 9):
        assert 8 * u + 8 < 6 * u + 25, u
    for u in range(9, 500):
        assert 8 * u + 8 >= 6 * u + 25, u
    for u in range(0, 100000):
        assert 16 * u + 64 >= 6 * u + 25, u
    print("[B] (Q): 8u+8 < G_Q=6u+25 iff u<=8; 16u+64 >= G_Q always: OK")

    # [C] grid under gate consequences L<=n, u<=n (and u>=3, L>=2)
    worst = None
    for n in [2, 3, 5, 17, 100, 1000, 10 ** 6]:
        for L in range(2, 200):
            if L > n:
                continue
            for u in [3, 4, 8, 9, 50, n]:
                if u > n:
                    continue
                t = corrected_total(n, L, u)
                bound = 2048 * (n * L) + L + 1024
                assert t <= bound, (n, L, u, t, bound)
                ratio = t / max(1, n * L)
                if worst is None or ratio > worst[0]:
                    worst = (ratio, n, L, u)
    # boundary shapes: L=n, u=n; L=2..17 for the (S) branch
    for n in range(2, 400):
        for L in [2, 17, 18, n]:
            if L < 2 or L > n:
                continue
            for u in [3, n]:
                t = corrected_total(n, L, u)
                assert t <= 2048 * (n * L) + L + 1024, (n, L, u)
    print("[C] corrected accounting <= 2048*(nL)+L+1024 under L<=n,u<=n: OK"
          " (worst grid ratio %.2f at n=%s L=%s u=%s)" % worst)

    # [D]
    for W in range(35, 200):
        for k in range(0, 16):
            assert k * W < 16 * W
        assert 2 ** 28 < 2 ** (16 * W)
        assert 2 ** 29 < 2 ** (16 * W)
        assert 10 ** 5 < 2 ** (16 * W)
        assert 10 ** 6 < 2 ** (16 * W)
        assert 10 ** 7 < 2 ** (16 * W)
        assert 180 < 2 ** (16 * W)
        assert 37 < 2 ** (16 * W)
    print("[D] Pw^k < 2^(16W) for k<16 and thresholds fit for W>=35: OK")

    print("OK: verify_506_guard_q9 all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
