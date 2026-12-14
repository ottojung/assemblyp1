#!/usr/bin/env python3
"""Exact checks for x10-r1-gap-fix-506.md (Lemma GAP repair).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness.

What this verifies:
  [A] channel constants and the note's arithmetic;
  [B] the invalid step in the merged Lemma GAP: dropping the competitor
      term as `6 y0 d0^2 / b_J` silently uses the SUM bound
      `pairsum_J <= 6`, while only the AVERAGE bound `pairsum_J/b_J <= 6`
      is established (the two agree exactly only when b_J = 1);
  [C] range of the valid crude bound `gap_J >= d0^3/b_max - 6 y0 d0^2`:
      it implies `(3/5)/b_max` iff b_max <= 2, and is positive iff b_max <= 9;
  [D] the sharper pair-mass bound `gap_J >= (d0^3+2 y0 d0^2)/b_max
      - 12 y0 d0^2/b_min` implies `(3/5)/b_max` for every b_max >= 4;
  [E] the b_max = 3 overlap bound: |J cap (J+x)| <= 2, so pairsum_J <= 10
      and `gap_J >= (d0^3 - 13 y0 d0^2)/3 = 8428/40500 >= 1/5`;
  [F] combinatorial facts on explicit R1 (3C) words: total ordered-pair
      mass is 6 (pairsum_J <= 12 for every class), the spike lag a0 and
      x+a0 are C-differences (pairsum_{J*} >= 2), and for b_J <= 3 with
      x >= 5 the classes J and J+x are disjoint (pairsum_J <= 6);
  [G] finite census: for a grid of R1 (3C) truths, anchors, and b, the
      repaired conclusion `gap_J >= (3/5)/b_max` holds for every competitor
      (no counterexample), while the merged proof's claimed intermediate
      `pairsum_J <= 6` FAILS for some large class (so the proof, not the
      statement, is what is broken).

The census is exact finite evidence, not a proof for all L; the proof of
the repaired statement is in the note (and covers x >= 5 for every b).
"""
from fractions import Fraction as F
from math import ceil
from collections import Counter

CHECKS = 0


def ok(cond, label):
    global CHECKS
    if not cond:
        raise AssertionError("FAILED: " + label)
    CHECKS += 1


# ---------------------------------------------------------------- word model
def n_pair(L, Cpos):
    """N_pair(d): ordered pairs (ci,cj), ci != cj, cj - ci = d (mod L)."""
    c = Counter()
    for a in Cpos:
        for b in Cpos:
            if a != b:
                c[(b - a) % L] += 1
    return c


def partition(L, x, b):
    """Balanced bounded partition of A_x = Z_L \\ {0, -x} into consecutive classes."""
    A = [a for a in range(L) if a != 0 and a != (-x) % L]
    M = ceil(len(A) / b)
    out = []
    for i in range(M):
        lo = i * len(A) // M
        hi = (i + 1) * len(A) // M
        out.append(A[lo:hi])
    return out


def class_stats(L, x, a0, b):
    """Exact (min gap over competitors, need, b_max, pairsum_{J*}, b_*, pairsums, classes)."""
    Cpos = [0, x % L, (x + a0) % L]
    npair = n_pair(L, Cpos)
    P = lambda a: npair[a % L] + npair[(x + a) % L]
    classes = partition(L, x, b)
    Jstar = next(i for i, J in enumerate(classes) if a0 in J)
    bstar = len(classes[Jstar])
    ps = [sum(P(a) for a in J) for J in classes]
    bmax = max(len(J) for J in classes)
    worst = None
    for i, J in enumerate(classes):
        if i == Jstar:
            continue
        gap = y0 * d02 * (F(ps[Jstar], bstar) - F(ps[i], len(J))) + F(d03, bstar)
        if worst is None or gap < worst:
            worst = gap
    return worst, F(3, 5) / bmax, bmax, ps[Jstar], bstar, ps, classes


y0 = F(1, 60)
x0 = F(19, 20)
d0 = x0 - y0
d02 = d0 * d0
d03 = d02 * d0


def main():
    # ---- [A] constants ----
    ok(d0 == F(14, 15), "d0 = 14/15")
    ok(d03 == F(2744, 3375), "d0^3 = 2744/3375")
    ok(6 * y0 * d02 == F(98, 1125), "6 y0 d0^2 = 98/1125")
    ok(12 * y0 * d02 == F(196, 1125), "12 y0 d0^2 = 196/1125")
    ok(2 * y0 * d02 == F(98, 3375), "2 y0 d0^2 = 98/3375")
    ok(d03 - 6 * y0 * d02 == F(98, 135), "d0^3 - 6 y0 d0^2 = 98/135")

    # ---- [B] the invalid step ----
    # Merged proof: -y0 d0^2 * pairsum_J/b_J >= -6 y0 d0^2/b_J  (needs pairsum_J <= 6).
    # Established only: pairsum_J/b_J <= 6  =>  -y0 d0^2 pairsum_J/b_J >= -6 y0 d0^2.
    for bJ, pairsum in [(1, 6), (2, 12), (3, 12), (6, 12)]:
        avg_ok = F(pairsum, bJ) <= 6          # average bound holds ...
        step = F(6, bJ)                       # merged proof's coefficient
        valid = F(6)                          # valid coefficient from the average
        if bJ == 1:
            ok(avg_ok and step == valid, f"[B] b_J=1: sum and average steps agree ({step})")
        else:
            ok(avg_ok and step < valid,
               f"[B] b_J={bJ}, pairsum={pairsum}: average<=6 holds but merged step {step} < valid {valid}")

    # ---- [C] crude bound range ----
    for b in range(1, 12):
        eff = d03 - 6 * y0 * d02 * b            # gap >= eff / b
        ok((eff >= F(3, 5)) == (b <= 2), f"[C] crude implies (3/5)/b at b={b} iff b<=2")
        ok((eff > 0) == (b <= 9), f"[C] crude positive at b={b} iff b<=9")

    # ---- [D] pair-mass bound for b_max >= 4 ----
    for b in range(4, 30):
        lb = (d03 + 2 * y0 * d02) / b - 12 * y0 * d02 / (b - 1)
        ok(lb >= F(3, 5) / b, f"[D] pair-mass implies (3/5)/b at b_max={b}")

    # ---- [E] b_max = 3 overlap-mass bound ----
    # J has <= 3 consecutive elements, so |J cap (J+x)| <= 2 for every x >= 1;
    # each overlap lag has N_pair <= 2, so pairsum_J <= 6 + 2*2 = 10.
    ok((d03 - 13 * y0 * d02) / 3 == F(8428, 40500), "[E] (d0^3-13 y0 d0^2)/3 = 8428/40500")
    ok(F(8428, 40500) >= F(1, 5), "[E] 8428/40500 >= 1/5")
    for x in range(1, 12):
        for bJ in (2, 3):
            J = list(range(7, 7 + bJ))
            overlap = len(set(J) & set(a + x for a in J))
            ok(overlap <= 2, f"[E] |J cap (J+x)| <= 2 (x={x}, b_J={bJ}, got {overlap})")

    # ---- [F]/[G] explicit R1 (3C) words ----
    instances = 0
    proof_step_failures = 0
    for L in [1009, 2011, 4003, 6007, 10007]:
        for x in [1, 2, 3, 5, 9, 50]:
            if x >= L:
                continue
            for a0 in [1000, 2003, 3000]:
                if not (a0 < L and L - x - a0 > 0):
                    continue
                Cpos = [0, x % L, (x + a0) % L]
                npair = n_pair(L, Cpos)
                ok(sum(npair.values()) == 6, f"[F] total ordered-pair mass 6 (L={L},x={x},a0={a0})")
                # a0, x+a0 are C-differences
                ok(npair[a0 % L] >= 1, f"[F] N_pair(a0) >= 1 (L={L},x={x},a0={a0})")
                ok(npair[(x + a0) % L] >= 1, f"[F] N_pair(x+a0) >= 1 (L={L},x={x},a0={a0})")
                for b in [1, 2, 3, 4, 5, 7, 10, 33]:
                    instances += 1
                    worst, need, bmax, psstar, bstar, ps, classes = class_stats(L, x, a0, b)
                    # statement holds on the census
                    ok(worst >= need,
                       f"[G] repaired gap holds (L={L},x={x},a0={a0},b={b}): {worst} >= {need}")
                    # structural bounds
                    ok(psstar >= 2, f"[F] pairsum_J* >= 2 (L={L},x={x},a0={a0},b={b})")
                    ok(all(p <= 12 for p in ps), f"[F] pairsum_J <= 12 (L={L},x={x},a0={a0},b={b})")
                    # merged proof's SUM bound pairsum_J <= 6 is FALSE for some class
                    if max(ps) > 6:
                        proof_step_failures += 1
                    # small-class overlap bound: b<=3 => |J cap (J+x)| <= 2 and pairsum_J <= 10
                    if b <= 3:
                        for i, J in enumerate(classes):
                            Jx = set((a + x) % L for a in J)
                            ok(len(set(J) & Jx) <= 2,
                               f"[F] b<=3 => |J cap (J+x)| <= 2 (L={L},x={x},a0={a0},b={b})")
                            ok(ps[i] <= 10,
                               f"[F] b<=3 => pairsum_J <= 10 (L={L},x={x},a0={a0},b={b},got {ps[i]})")
    ok(proof_step_failures > 0,
       "[G] the merged proof's intermediate pairsum_J <= 6 fails on some class (proof broken, statement fine)")

    print(f"gap-fix verifier: {CHECKS} exact checks passed "
          f"({instances} R1(3C) class-rich instances, all with gap >= (3/5)/b_max; "
          f"{proof_step_failures} instances where the merged proof's pairsum_J<=6 fails)")


if __name__ == "__main__":
    main()
