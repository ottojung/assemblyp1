#!/usr/bin/env python3
"""Verify spread-nearperiodic-hL13-506 (M2, h=L, epsilon=1/20).

Claim: for the hL11/hL12 known-candidate witness pair
  S1 = ACAGTCTG,  S2 = ACTGTCAG  (L=8, epsilon=1/20),
the signed exact-match statistic
  g(Y) = [Y == S1] - [Y == S2]
is O(L)-computable per read (two length-L comparisons) and separates the pair
with an explicit Hoeffding finite-sample certificate.  This is a
known-candidate certified subclass only (not a blind/uniform M2 algorithm).

Read model (M2, h=L): Y_j = S_{R+j}, R uniform on Z_L, iid symmetric
substitution with epsilon=1/20.  Exact integer representation:
  P_S(y) = W_S(y) / (L * 60^L),  W_S(y)=sum_{r=0}^{L-1} 57^{m(r,y)},
  m(r,y)=#{j : y_j == S_{r+j}}.

Stdlib only; python3 -I.  --mutate flips one key assertion and exits 1.
"""

from __future__ import annotations

import argparse
import math
from fractions import Fraction
from itertools import product

ALPH = "ACGT"
IDX = {c: i for i, c in enumerate(ALPH)}
Q = 4
L = 8
S1 = "ACAGTCTG"
S2 = "ACTGTCAG"


def rot_idx(s: str, r: int) -> list[int]:
    t = s[r:] + s[:r]
    return [IDX[c] for c in t]


def is_primitive(s: str) -> bool:
    n = len(s)
    return not any(n % p == 0 and s[:p] * (n // p) == s for p in range(1, n))


def rotations(s: str) -> set[str]:
    return {s[r:] + s[:r] for r in range(len(s))}


def histogram(s: str) -> tuple[int, ...]:
    return tuple(s.count(c) for c in ALPH)


def pair_matrix(s: str, d: int) -> list[list[int]]:
    n = len(s)
    m = [[0] * Q for _ in range(Q)]
    for j in range(n):
        a = IDX[s[j]]
        b = IDX[s[(j + d) % n]]
        m[a][b] += 1
    return m


def all_lag_pair_matrices_equal(s1: str, s2: str) -> bool:
    n = len(s1)
    return all(pair_matrix(s1, d) == pair_matrix(s2, d) for d in range(1, n))


POW57 = [57 ** m for m in range(L + 1)]
R1 = [rot_idx(S1, r) for r in range(L)]
R2 = [rot_idx(S2, r) for r in range(L)]
DENOM = L * (60 ** L)  # 8 * 60^8


def weight(S_rots: list[list[int]], y: tuple[int, ...]) -> int:
    total = 0
    for Sr in S_rots:
        m = ((y[0] == Sr[0]) + (y[1] == Sr[1]) + (y[2] == Sr[2]) + (y[3] == Sr[3])
             + (y[4] == Sr[4]) + (y[5] == Sr[5]) + (y[6] == Sr[6]) + (y[7] == Sr[7]))
        total += POW57[m]
    return total


def full_law_diff_count() -> int:
    # hL12 precondition: laws differ (not just same)
    count_diff = 0
    for y in product(range(Q), repeat=L):
        if weight(R1, y) != weight(R2, y):
            count_diff += 1
    return count_diff


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    # --- hL11/hL12 witness preconditions ---
    assert S1 == "ACAGTCTG"
    assert S2 == "ACTGTCAG"
    assert len(S1) == L == 8
    assert histogram(S1) == (2, 2, 2, 2)
    assert histogram(S2) == (2, 2, 2, 2)
    assert is_primitive(S1)
    assert is_primitive(S2)
    assert S2 not in rotations(S1)
    assert S1 != S2
    assert all_lag_pair_matrices_equal(S1, S2), "hL11 precondition"
    assert full_law_diff_count() == 32080, "hL12 precondition: full laws differ"

    # --- exact probabilities of the two candidate strings ---
    y1 = tuple(IDX[c] for c in S1)
    y2 = tuple(IDX[c] for c in S2)
    w11 = weight(R1, y1)  # W_{S1}(S1)
    w12 = weight(R1, y2)  # W_{S1}(S2)
    w21 = weight(R2, y1)  # W_{S2}(S1)
    w22 = weight(R2, y2)  # W_{S2}(S2)

    assert w11 == 111429167674504
    assert w22 == 111429167674504
    assert w12 == 68603450504
    assert w21 == 68603450504

    p11 = Fraction(w11, DENOM)
    p12 = Fraction(w12, DENOM)
    p21 = Fraction(w21, DENOM)
    p22 = Fraction(w22, DENOM)

    # symmetry (exact)
    assert p11 == p22
    assert p12 == p21
    assert p11 == Fraction(13928645959313, 167961600000000)
    assert p12 == Fraction(8575431313, 167961600000000)

    # --- signed exact-match statistic g(Y) = [Y==S1] - [Y==S2] ---
    # E[g | S1] = P_{S1}(S1) - P_{S1}(S2)
    # E[g | S2] = P_{S2}(S1) - P_{S2}(S2)
    gap1 = p11 - p12
    gap2 = p21 - p22
    assert gap1 == Fraction(108750551, 1312200000)
    assert gap2 == -gap1
    sep = gap1 - gap2  # = 2*gap1
    assert sep == Fraction(108750551, 656100000)
    assert gap1 > 0

    # --- Hoeffding finite-sample certificate (known-candidate pair) ---
    # g(Y) in {-1,0,1} ⊂ [-1,1], range 2.
    # Let G_n = (1/n) sum_{i=1}^n g(Y_i).
    # Hoeffding: P(G_n - E[G_n] <= -t) <= exp(-2 n t^2 / 4) = exp(-n t^2 / 2).
    # Under S1: E[G_n]=gap1, t=gap1 => P_{S1}(G_n <= 0) <= exp(-n * gap1^2 / 2).
    # Under S2: symmetric => P_{S2}(G_n >= 0) <= exp(-n * gap1^2 / 2).
    # Decision rule: declare S1 if G_n > 0, else S2.  (Tie G_n==0 goes to S2;
    # this only makes the S1-error bound looser by <=, so both are <= exp(-n*gap1^2/2).)
    # Want exp(-n * gap1^2 / 2) <= delta.
    # Sufficient: n >= 2 * ln(1/delta) / gap1^2.

    delta0 = Fraction(1, 8)
    # Use rational bound ln(8) <= 208/100 = 52/25.
    assert Fraction(208, 100) > Fraction(207944154, 100000000)  # ln(8) ~ 2.07944154
    assert float(Fraction(208, 100)) >= math.log(8)
    ln8_upper = Fraction(208, 100)  # = 52/25
    n_sufficient_rational = 2 * ln8_upper / (gap1 * gap1)
    # compute exact value
    # gap1^2 = (108750551/1312200000)^2
    g2 = gap1 * gap1
    n_formula = Fraction(2) * ln8_upper / g2
    assert n_formula == Fraction(2 * 208, 100) / g2
    # numeric check
    n_float = float(n_formula)
    assert 605 < n_float < 607
    n_cert = 606  # ceil
    assert n_formula <= n_cert

    # direct numeric Hoeffding check for the certified n
    # exp(-n * gap1^2 / 2) <= delta0
    hoeffding_lhs = math.exp(-n_cert * float(gap1) * float(gap1) / 2.0)
    assert hoeffding_lhs <= float(delta0)
    assert hoeffding_lhs < 0.125

    # also verify the formula gives the same for the exact delta
    # n >= 2*ln(1/delta)/gap1^2 <=> n*gap1^2/2 >= ln(1/delta)
    assert n_cert * float(gap1) * float(gap1) / 2.0 >= math.log(8)

    # --- O(L) computability witness (explicit) ---
    # g(y) compares y to S1 and S2: at most 2*L character comparisons, O(1) memory.
    # We verify by evaluating g on the four relevant strings.
    def g(y_str: str) -> int:
        return (1 if y_str == S1 else 0) - (1 if y_str == S2 else 0)

    assert g(S1) == 1
    assert g(S2) == -1
    assert g("AAAAAAAA") == 0
    assert g(S1[1:] + S1[:1]) == 0  # a rotation is not the same string

    # --- sanity: empirical mean over full law equals exact gap (exhaustive) ---
    # E[g|S1] = sum_y P_{S1}(y) g(y) = P_{S1}(S1)-P_{S1}(S2)
    # compute exhaustively as a cross-check
    eg1 = Fraction(0, 1)
    eg2 = Fraction(0, 1)
    y1t = y1
    y2t = y2
    for y in product(range(Q), repeat=L):
        gy = (1 if y == y1t else 0) - (1 if y == y2t else 0)
        if gy == 0:
            continue
        if gy == 1:
            eg1 += Fraction(weight(R1, y), DENOM)
            eg2 += Fraction(weight(R2, y), DENOM)
        else:
            eg1 -= Fraction(weight(R1, y), DENOM)
            eg2 -= Fraction(weight(R2, y), DENOM)
    assert eg1 == gap1
    assert eg2 == gap2

    if args.mutate:
        # flip the key boundary: claim the gap is zero / no separation
        assert gap1 == 0

    print("hL13 witness pair: S1={}, S2={}, L={}, eps=1/20".format(S1, S2, L))
    print("hL11 precondition: all-lag pair-count matrices collide = {}".format(
        all_lag_pair_matrices_equal(S1, S2)))
    print("hL12 precondition: full read laws differ (count_diff=32080/65536)")
    print("P_S1(S1)=P_S2(S2) = {}".format(p11))
    print("P_S1(S2)=P_S2(S1) = {}".format(p12))
    print("g(Y)=[Y==S1]-[Y==S2], range in {-1,0,1}, O(L) per read (2*L comparisons)")
    print("E[g|S1] = {} (~{:.12f})".format(gap1, float(gap1)))
    print("E[g|S2] = {} (~{:.12f})".format(gap2, float(gap2)))
    print("separation E[g|S1]-E[g|S2] = {} (~{:.12f})".format(sep, float(sep)))
    print("Hoeffding (known-candidate pair, decision G_n>0 => S1 else S2):")
    print("  P(error | Si) <= exp(-n * gap1^2 / 2)")
    print("  ln(8) <= 52/25 = {} (verified)".format(ln8_upper))
    print("  sufficient n >= 2*ln(1/delta)/gap1^2; for delta=1/8: n >= {} (~{:.6f})".format(n_formula, n_float))
    print("  certified n = {} => Hoeffding error <= {:.12f} <= 1/8".format(n_cert, hoeffding_lhs))
    print("conclusion: O(L)-computable signed exact-match statistic separates the hL11/hL12")
    print("  known-candidate witness pair with explicit finite-sample certificate;")
    print("  certified subclass only (known pair), not a blind/uniform M2 algorithm.")
    print("verify_506_spread_nearperiodic_hL13: OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
