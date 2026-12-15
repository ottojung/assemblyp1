#!/usr/bin/env python3
"""Independent finite checks for the review of AssemblyP1/Noisy5BLGuardQ6.lean
(#506 milestone 3, exactly eps = 1/20).

Pure standard library with `fractions.Fraction`; no floating point in any
decision, no randomness.  This checker was written independently from
docs/research/verify_506_guard_q6.py (the author's verifier); it checks the
numeric content of the reviewed statements, not the Lean proofs.

Checks:
  [A] sharper (Q) tail, u = 3..200:
      C(6u+25, 3u+13) * (6u+25/(49(u+2)))^(3u+13) <= 2^-(u+4)  (exact);
      reports the tightest exact ratio.
  [B] the four failure allocations, u = 3..200:
      large-L (V)+(UM)+(BND)+(Q) = 2^-(u+2)+2^-(u+2)+2^-(u+3)+2^-(u+4)
             = 15*2^-(u+4) <= 2^-u;
      small-L (V)+(S)+(UM)+(BND) = 2^-(u+2)+2^-(u+34)+2^-(u+2)+2^-(u+3)
             = (7/8)*2^-u + 2^-(u+34) <= 2^-u;
      and the (U') term 2^-(u+2) added in both final `1 - 2^-u` steps.
  [C] hS is not removable: for u = 3..200, 0 < 1 - 2^-(u+34) (hS is a
      non-trivial lower bound) and 0 < 1 - 2^-u (the claimed conclusions are
      non-trivial); also 2^-(u+34) <= 2^-(u+3) (used to compose the small-L
      branch to 2^-u).
  [D] non-vacuity witness (L, u, n) = (17, 3, 10^11): the integer gate and
      both real thresholds hold with log 17 < 3 (rigorous: e > 271/100 from
      the partial series and 17 < (271/100)^3), GQ 3 = 43 <= n, the accept
      constant 1 - 2^-3 is positive, and Sconj := fun _ => True satisfies hS
      (Pr = 1 >= 1 - 2^-34).
  [E] the (S)-threshold chain: 14*10^6 <= 2^29 and 34 <= 13u for u >= 3
      (so 10^6 L(u+34+ln L) <= 2^29 L(u+ln L) for L >= 1).
"""

from fractions import Fraction
import math

fails = 0


def check(name, ok, detail=""):
    global fails
    if ok:
        print("[ok] " + name + (" " + detail if detail else ""))
    else:
        fails += 1
        print("[FAIL] " + name + (" " + detail if detail else ""))


def half(k):
    return Fraction(1, 2 ** k)


def main():
    # [A] sharper (Q) tail, exact.
    worst = None
    worst_u = None
    for u in range(3, 201):
        G = 6 * u + 25
        k = G // 2 + 1
        assert k == 3 * u + 13
        q = Fraction(G, 49 * (u + 2))
        lhs = math.comb(G, k) * q ** k
        bound = half(u + 4)
        if lhs > bound:
            check("[A] u=%d" % u, False, "%s > %s" % (lhs, bound))
            break
        ratio = bound / lhs
        if worst is None or ratio < worst:
            worst, worst_u = ratio, u
    else:
        check("[A] C(6u+25,3u+13)(6u+25/(49(u+2)))^(3u+13) <= 2^-(u+4), u=3..200",
              True, "(tightest at u=%d, exact ratio %s)" % (worst_u, worst))

    # [B] allocations (five terms each: the four non-U' conjuncts plus (U')).
    for u in range(3, 201):
        large = (half(u + 2) + half(u + 2) + half(u + 3) + half(u + 4)
                 + half(u + 2))
        small = (half(u + 2) + half(u + 34) + half(u + 2) + half(u + 3)
                 + half(u + 2))
        if not (large == 15 * half(u + 4) and large <= half(u)):
            check("[B] large-L u=%d" % u, False, str(large))
            break
        if not (small == Fraction(7, 8) * half(u) + half(u + 34) and small <= half(u)):
            check("[B] small-L u=%d" % u, False, str(small))
            break
    else:
        check("[B] large-L total = 15*2^-(u+4) <= 2^-u; small-L total = "
              "(7/8)2^-u + 2^-(u+34) <= 2^-u, u=3..200", True)

    # [C] hS is not removable; powers used in the composition.
    okc = all(0 < 1 - half(u + 34) and 0 < 1 - half(u) and half(u + 34) <= half(u + 3)
              for u in range(3, 201))
    check("[C] 0 < 1-2^-(u+34), 0 < 1-2^-u, 2^-(u+34) <= 2^-(u+3), u=3..200", okc)

    # [D] non-vacuity witness at L = 17, u = 3, n = 10^11.
    L, u, n = 17, 3, 10 ** 11
    ceil_log2_L = 5  # 2^4 < 17 <= 2^5
    assert 2 ** 4 < L <= 2 ** 5
    gate_ok = 10 ** 7 * L * (u + ceil_log2_L + 3) <= n
    # log 17 < 3: e > 271/100 (partial series 1+1+1/2+1/6+1/24+1/120)
    # and (271/100)^3 > 17.
    e_lower = 1 + 1 + Fraction(1, 2) + Fraction(1, 6) + Fraction(1, 24) + Fraction(1, 120)
    log_lt_3 = e_lower > Fraction(271, 100) and Fraction(271, 100) ** 3 > 17
    th28 = 2 ** 28 * L * (u + 2 + 3) <= n
    th29 = 2 ** 29 * L * (u + 3) <= n
    gq = 6 * u + 25
    accept_pos = 1 - half(u) > 0
    hS_witness = 1 - half(u + 34) <= 1
    check("[D] witness L=17,u=3,n=10^11: gate, both thresholds (log 17 < 3), "
          "GQ=43<=n, accept constant > 0, hS with Sconj := True",
          gate_ok and log_lt_3 and th28 and th29 and gq <= n and accept_pos and hS_witness,
          "(gate term %d, 2^28 term %d, 2^29 term %d)"
          % (10 ** 7 * L * (u + ceil_log2_L + 3), 2 ** 28 * L * (u + 5), 2 ** 29 * L * (u + 3)))

    # [E] (S)-threshold chain.
    check("[E] 14*10^6 <= 2^29 and 34 <= 13u for u >= 3",
          14 * 10 ** 6 <= 2 ** 29 and all(34 <= 13 * u for u in range(3, 201)))

    print("OK" if fails == 0 else "FAILED (%d)" % fails)
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
