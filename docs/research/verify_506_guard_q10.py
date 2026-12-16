#!/usr/bin/env python3
"""Finite arithmetic verifier for docs/research/lean-506-guard-q10-506.md.

Standard library only, exact integer arithmetic, no randomness.

Checks:
  [A] the instruction counts of the fixed (V)/(UM) program and the
      block/sequence cost arithmetic: readCode = 2*7+1 = 15,
      vSeg1..vSeg4 = 11,13,13,17 and vCode = 57, umSeg1/umSeg2 = 21,19
      and umCode = 41, vumBody = 115, vumLoop = 4*(1+115)+1 = 465,
      whole stage = 525;
  [B] the word-fit exponent pattern: every intermediate of the program is
      bounded by Pw^k with k < 16 (the largest exponent is 14), and the
      two squared-comparison cross products satisfy the exponent
      conditions of sqLe_cross_fit (2a+d<16 and c+2b<16 for (V), and for
      (UM));
  [C] the register allocations used simultaneously are pairwise
      distinct (persistent invariants disjoint from the per-letter
      scratch registers);
  [D] the constant stage cost is O(nL): 525 <= 512*(n*L) + 512 for every
      n*L >= 1.

These are arithmetic statements about the program as written in the
note; they are not Runs costs of blocks whose derivations are not
proved (see the note).
"""
import sys


# [A] instruction counts as in AssemblyP1/Noisy5BLGuardRAM2.lean
PRE = 26
READ = 7
VSEG = [5, 6, 6, 8]
UMSEG = [10, 9]


def block_cost(k):
    return 2 * k + 1


def seq_cost(*cs):
    # Runs.seq: 1 + cost a + cost b
    total = cs[0]
    for c in cs[1:]:
        total = 1 + total + c
    return total


def main():
    ok = True

    # [A]
    read_cost = block_cost(READ)
    assert read_cost == 15
    vseg_costs = [block_cost(k) for k in VSEG]
    assert vseg_costs == [11, 13, 13, 17]
    v_cost = seq_cost(*vseg_costs)
    assert v_cost == 57, v_cost
    umseg_costs = [block_cost(k) for k in UMSEG]
    assert umseg_costs == [21, 19]
    um_cost = seq_cost(*umseg_costs)
    assert um_cost == 41, um_cost
    body_cost = seq_cost(read_cost, v_cost, um_cost)
    assert body_cost == 115, body_cost
    loop_cost = 4 * (1 + body_cost) + 1
    assert loop_cost == 465, loop_cost
    pre_cost = block_cost(PRE)
    assert pre_cost == 53
    stage_cost = seq_cost(pre_cost, loop_cost, block_cost(2))
    assert stage_cost == 525, stage_cost
    print("[A] stage cost arithmetic: read 15, vCode 57, umCode 41, body 115,"
          " loop 465, stage 525: OK")

    # [B] word-fit exponent pattern
    # exponents used by the VumFits fields (see the note Section 2)
    exponents = [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14]
    for W in range(1, 200):
        for k in exponents:
            assert k < 16 and k * W < 16 * W
    # sqLe_cross_fit conditions: (V) f.num <= Pw^6, f.den <= Pw^3,
    # t.num <= Pw^6, t.den <= Pw^2; (UM) f.num <= Pw^4, f.den <= Pw^3,
    # t.num <= Pw^3, t.den <= Pw^1
    for (a, b, c, d) in [(6, 3, 6, 2), (4, 3, 3, 1)]:
        assert 2 * a + d < 16, (a, b, c, d)
        assert c + 2 * b < 16, (a, b, c, d)
    print("[B] all intermediate exponents < 16 (max 14) and both cross-product"
          " exponent conditions hold: OK")

    # [C] simultaneous register allocation
    N, L, ONE, A2 = 0, 1, 10, 13
    SUMB, SQB, ADR = 15, 16, 9
    V, U, CNTG, OKV, OKU = 2, 3, 17, 18, 19
    FIVE_N, L59, RHS_V, RHS_U, NL = 20, 21, 22, 23, 4
    S, Q, C, P, M, D, T1, T2 = 24, 25, 26, 27, 28, 29, 30, 31
    persistent = [N, L, ONE, SUMB, SQB, ADR, V, U, CNTG, OKV, OKU,
                  FIVE_N, L59, RHS_V, RHS_U, NL]
    scratch = [S, Q, C, P, M, D, T1, T2]
    allregs = persistent + scratch
    assert len(set(allregs)) == len(allregs), "register collision"
    assert all(0 <= x < 32 for x in allregs)
    print("[C] %d simultaneously used registers are pairwise distinct and < 32:"
          " OK" % len(allregs))

    # [D]
    for nL in range(1, 10 ** 6):
        assert stage_cost <= 512 * nL + 512
    print("[D] constant stage cost 525 <= 512(nL)+512 for nL >= 1: OK")

    print("OK: verify_506_guard_q10 all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
