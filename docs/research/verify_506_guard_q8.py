#!/usr/bin/env python3
"""Finite exact checks for docs/research/lean-506-guard-q8-506.md (#506 Q8).

Standard library only; exact integer arithmetic; no randomness; no floating
point in any decision.  It cross-checks the arithmetic displayed in the note:

  [A] word width: W = log2(nL+L+2)+8, width = 16W; under the gate W >= 35 and
      the thresholds 2^28, 2^29, 10^5, 10^6, 10^7 are below 2^width;
  [B] the per-stage cross-product exponents satisfy 2a+d < 16 and c+2b < 16
      (so both products of every exact comparison fit one word);
  [C] the stage-cost bound: stageCost(n,L,u) <= 1024*(n*L) + L + 64 for the
      worst admissible parameters, and guardCost below the gate is 4+L;
  [D] small-L constants: 59^16 <= 2^96, 56^16 <= 2^96, 64^16 = 2^96, and
      2*59^16 <= 2^97;
  [E] the gate implies L <= n and u <= n (used in the cost proof).

It does not check any proof and is not evidence beyond the listed instances.
"""

import sys


def wbits(n, L):
    # Nat.log 2 (n*L+L+2) + 8
    m = n * L + L + 2
    k = 0
    while 2 ** (k + 1) <= m:
        k += 1
    return k + 8


def gate_holds(n, L, u):
    # gate: 10^7 * L * (u + ceilLog2 L + 3) <= n
    k = 0
    while 2 ** k < L:
        k += 1  # ceilLog2 L
    return 10 ** 7 * L * (u + k + 3) <= n


def stage_cost(n, L, u):
    c = 4 + (L * L + 2 * L + 4) + (8 * (n * L) + 8) + (16 * (n * L) + 16 * (L * L) + 8)
    c += (8 * u + 8) + (200 * (n * L) + 4 if L <= 17 else 0) + 8 + L
    return c


def main():
    ok = True
    msgs = []

    def check(cond, msg):
        nonlocal ok
        msgs.append(("OK  " if cond else "FAIL") + " " + msg)
        ok = ok and cond

    # [A] width and thresholds
    for (n, L, u) in [(6 * 10 ** 7, 2, 3), (10 ** 9, 17, 3), (10 ** 12, 100, 40)]:
        if not gate_holds(n, L, u):
            continue
        W = wbits(n, L)
        check(W >= 35, f"[A] gate({n},{L},{u}) => W={W} >= 35")
        check(2 ** 29 < 2 ** (16 * W), f"[A] 2^29 < 2^width at W={W}")
        check(10 ** 7 < 2 ** (16 * W), f"[A] 10^7 < 2^width at W={W}")
    # smallest gate-satisfying n for L=2, u=3: 10^7*2*(3+1+3) = 1.4*10^8
    check(gate_holds(14 * 10 ** 7, 2, 3), "[A] n=1.4*10^8, L=2, u=3 satisfies the gate")
    check(not gate_holds(14 * 10 ** 7 - 1, 2, 3), "[A] one read fewer does not")

    # [B] cross-product exponents (a,b,c,d) per stage
    stages = {
        "(V)": (6, 3, 6, 2),
        "(UM)": (5, 2, 3, 1),
        "(BND)": (5, 2, 5, 1),
        "(Q)": (7, 3, 5, 1),
        "(S)": (6, 4, 7, 1),
    }
    for name, (a, b, c, d) in stages.items():
        check(2 * a + d < 16 and c + 2 * b < 16,
              f"[B] {name}: 2*{a}+{d}={2*a+d}<16, {c}+2*{b}={c+2*b}<16")

    # [C] stage cost bound, worst case L<=17 branch
    for (n, L, u) in [(6 * 10 ** 7, 2, 3), (10 ** 8, 17, 3), (10 ** 10, 17, 3),
                     (10 ** 12, 100, 40)]:
        if gate_holds(n, L, u):
            check(stage_cost(n, L, u) <= 1024 * (n * L) + L + 64,
                  f"[C] stageCost({n},{L},{u})={stage_cost(n, L, u)} <= 1024(nL)+L+64")
    L = 100
    n = 5
    check(4 + L <= 1024 * (n * L) + L + 64, "[C] below-gate cost 4+L is within the bound")

    # [D] small-L constants
    check(59 ** 16 <= 2 ** 96, "[D] 59^16 <= 2^96")
    check(56 ** 16 <= 2 ** 96, "[D] 56^16 <= 2^96")
    check(64 ** 16 == 2 ** 96, "[D] 64^16 = 2^96")
    check(2 * 59 ** 16 <= 2 ** 97, "[D] 2*59^16 <= 2^97")

    # [E] gate implies L<=n and u<=n
    for (n, L, u) in [(6 * 10 ** 7, 2, 3), (10 ** 8, 17, 3), (10 ** 12, 100, 40)]:
        if gate_holds(n, L, u):
            check(L <= n and u <= n, f"[E] gate({n},{L},{u}) => L<=n and u<=n")

    for m in msgs:
        print(m)
    print("OK" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
