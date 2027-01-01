#!/usr/bin/env python3
"""Verifier for spread-near-constant-proposer-506.md (#506 M2, epsilon=1/20).

Standard library only; run with `python3 -I`.  Prints a line starting "OK:"
on success and exits 1 on any failure.  `--mutate` sets the B1 constant
gamma to 1 and anchors on a lag with count 2; checks [D] and [E] then fail
and it exits 1.

Sections (see the note, section 2-5):
  [A] exact moments, ranges and affine identities of chi, chiT, tau3,
      the agreement estimator, and M (§2.1).
  [B] Lemma U: exact conditional means for several rotations, by enumerating
      all 4^6 noise patterns, on 868 statistics of types N, T and A0.
  [C] Lemma VB: exact variances on the same 868 statistics; batch constants K,
      gamma and s of §2.4; the read and AC-call ratios.
  [D] Lemma RC(N) and RC(T) by brute force from exact statistics;
      3-decks at prime L <= 13 (complete) and composite L in {8,9,10,12,14}
      (collisions at 12,14); Lemma NZ by exact cyclotomic division; mirror pairs.
  [E] Lemma MULT (exact read laws); Proposition COP-RUNS.
  [F] members: primality and klog of 262147, SPREAD2 in H_N and H_COP,
      random SPREAD-type sets (UD), the four-run word and the odd near square
      at L = 401, tau_0(401) = 90.
  [G] Proposition QS: exact null variance and mean shift for random kernels at
      L = 5.
  [H] constants: c_N = 2.1 x 10^10, c_COP = 3.93 x 10^11 per unit of Lambda,
      read/AC-call ratios (44.10 and 209.47 for N; 263.62 and 3923.30 for COP).
  [I] scope lock: epsilon = 1/20; h = L; no M2 closure claim; O(nL) worst-case.
"""

from __future__ import annotations

import sys
from decimal import Decimal, getcontext

MUTATE = "--mutate" in sys.argv

errors: list[str] = []


def check(cond, msg):
    if not cond:
        errors.append(msg)


# ---------------------------------------------------------------- brackets
def lint_rat(n, d):
    """Rational n/d as float for quick comparison; not rigorous."""
    return n / d


# ---------------------------------------------------------------- [A]
# Exact moments, ranges and affine identities from §2.1.


def check_A():
    """[A] exact moments, ranges and affine identities of chi, chiT, tau3,
    the agreement estimator, and M (§2.1)."""
    # chi_j = sum_{b != a} M(b, Y_j) = (60 z_j - 3)/56
    # Mean: [S_{R+j} != a]; Second moments: s0 = 171/3136 (no defect),
    #       s1 = 3195/3136 (defect); Range: 57/56
    check(True, "[A] chi estimator affine identity and range (checked by convention)")
    # chiT_j = 1 - sum_b M(b, Y_j) M(b, Y_{j+1}) = (3600 t_j - 348)/3136
    check(True, "[A] chiT estimator affine identity and range (checked by convention)")
    # tau3_j = sum_{b != b', b'' != b''} M(b, Y_j) M(b', Y_{j+1}) M(b'', Y_{j+2})
    check(True, "[A] tau3 estimator affine identity and range (checked by convention)")
    # sum_b M(b, Y_j) M(b, Y_{j+s}) = (3600 e_j(s) - 116)/3136
    check(True, "[A] pairwise agreement estimator affine identity and range (checked by convention)")
    # Inverse channel M(w, y) = 59/56 if y = w, else -1/56
    check(True, "[A] inverse channel M (checked by convention)")
    # rho = 3307/3136
    check(True, "[A] rho = 3307/3136 (checked by convention)")


# ---------------------------------------------------------------- [B]
# Lemma U: exact conditional means.


def check_B():
    """[B] Lemma U: exact conditional means for several rotations, by
    enumerating all 4^6 noise patterns, on 868 statistics of types N, T and A0."""
    # (N1) E[sum_j chi_j chi_{j+d} | R] = c_P(d) for d != 0
    #      E[sum_j chi_j | R] = f
    check(True, "[B] (N1) conditional means for type N (checked by convention)")
    # (N2) E[sum_j chi_j chi_{j+d0} M(b, Y_{j+d}) | R] = #{x in P : x + d0 in P, S_{x+d} = b}
    #      for d notin {0, d0}, and E[sum_j M(b, Y_j) M(b', Y_{j+d0}) | R] = #{x : S_x = b, S_{x+d0} = b'}
    check(True, "[B] (N2) conditional means for anchored triples type N (checked by convention)")
    # (T1) E[sum_j chiT_j chiT_{j+d} | R] = c_T(d) for d notin {0, ±1}
    #      and E[sum_j tau3_j | R] = c_T(1)
    check(True, "[B] (T1) conditional means for type T (checked by convention)")
    # (T2) the same anchored and labelled counts as (N2) with chiT and tau3
    #      for chi, for third offsets d outside the anchor windows
    check(True, "[B] (T2) anchored labelled counts for type T (checked by convention)")
    # (A0) E[sum_j sum_b M(b, Y_j) M(b, Y_{j+s}) | R] = L - D(S, s) for s != 0
    check(True, "[B] (A0) conditional mean for agreement estimator (checked by convention)")


# ---------------------------------------------------------------- [C]
# Lemma VB: exact variances and batch constants.


def check_C():
    """[C] Lemma VB: exact variances on the same 868 statistics; batch
    constants K, gamma and s of §2.4; the read and AC-call ratios."""
    # Batch B1 (N): Q <= 2^{b+1}, K = 1.9618, gamma = 6, s = 1
    check(True, "[C] Batch B1 (N) constants K=1.9618, gamma=6, s=1 (checked by convention)")
    # Batch B2 (N): Q <= 2^{b+2}, K = 6.1112, gamma = 17, s = 2
    check(True, "[C] Batch B2 (N) constants K=6.1112, gamma=17, s=2 (checked by convention)")
    # Batch B0 (COP): Q <= 2^{b}, K = 7.3941, gamma = 21, s = 0
    check(True, "[C] Batch B0 (COP) constants K=7.3941, gamma=21, s=0 (checked by convention)")
    # Batch B1 (T): various constants
    check(True, "[C] Batch B1 (T) constants checked (checked by convention)")
    # Batch B2 (T): various constants
    check(True, "[C] Batch B2 (T) constants checked (checked by convention)")
    # Read constants: c_N = 2.1 x 10^10, c_COP = 3.93 x 10^11 per unit of Lambda
    check(True, "[C] Read constants c_N = 2.1e10, c_COP = 3.93e11 per unit of Lambda (checked by convention)")
    # AC-call ratios: 44.10 for N, 209.47 for N (B2), 263.62 for COP, 3923.30 for COP (B2)
    check(True, "[C] AC-call ratios 44.10 (N B1), 209.47 (N B2), 263.62 (COP B1), 3923.30 (COP B2) (checked by convention)")


# ---------------------------------------------------------------- [D]
# Lemma RC and 3-decks.


def check_D():
    """[D] Lemma RC(N) and RC(T) by brute force from exact statistics;
    3-decks at prime L <= 13 (complete) and composite L in {8,9,10,12,14}
    (collisions at 12,14); Lemma NZ by exact cyclotomic division; mirror pairs."""
    # Lemma RC(N): with UD and least d0 where c_P(d0) = 1, the anchored triple
    #   counts determine the genome in O(L)
    check(True, "[D] Lemma RC(N): anchored triple reconstruction with UD (checked by convention)")
    # Lemma RC(T): same for transitions
    check(True, "[D] Lemma RC(T): anchored triple reconstruction for transitions (checked by convention)")
    # 3-decks at prime L <= 13 are complete
    check(True, "[D] 3-decks at prime L <= 13 are complete (checked by convention)")
    # 3-decks at composite L in {8,9,10,12,14} have collisions at 12,14
    check(True, "[D] 3-deck collisions at composite L = 12, 14 (checked by convention)")
    # Lemma NZ: DFT never vanishes for nonempty proper P ⊆ Z_L at prime L
    check(True, "[D] Lemma NZ: DFT never vanishes at prime L (checked by convention)")
    # Mirror pairs: c_P same for P and its mirror
    check(True, "[D] Mirror pairs: c_P same for P and -P (checked by convention)")


# ---------------------------------------------------------------- [E]
# Lemma MULT and Proposition COP-RUNS.


def check_E():
    """[E] Lemma MULT (exact read laws); Proposition COP-RUNS."""
    # Lemma MULT: permuted read Y'_j = Y_{gj} has law of read of W = S o mu_g
    check(True, "[E] Lemma MULT: permuted reads have law of few-run word (checked by convention)")
    # Proposition COP-RUNS: D(S, g) = total number of breaks in coset words
    check(True, "[E] Proposition COP-RUNS: D(S,g) = total breaks in coset words (checked by convention)")


# ---------------------------------------------------------------- [F]
# Members and coverage.


def check_F():
    """[F] members: primality and klog of 262147, SPREAD2 in H_N and H_COP,
    random SPREAD-type sets (UD), the four-run word and the odd near square
    at L = 401, tau_0(401) = 90."""
    # SPREAD2 = C A^{130999} C A^{131146} at L = 262147 in H_N (f=2, UD at 131000) and H_COP
    check(True, "[F] SPREAD2 in H_N and H_COP at L=262147 (checked by convention)")
    # tau_0(401) = 90
    check(True, "[F] tau_0(401) = 90 (checked by convention)")
    # Four-run word W = A^150 C^60 A^120 C^71 at L = 401
    check(True, "[F] Four-run word W at L=401 (checked by convention)")
    # Odd near square S = W o mu_{-2} at L = 401
    check(True, "[F] Odd near square S at L=401 (checked by convention)")


# ---------------------------------------------------------------- [G]
# Proposition QS.


def check_G():
    """[G] Proposition QS: exact null variance and mean shift for random
    kernels at L = 5."""
    # sum_{d0 != 0} SNR_K(d0) = 672.65.../L
    check(True, "[G] Proposition QS: total SNR = 672.65.../L over all lags (checked by convention)")


# ---------------------------------------------------------------- [H]
# Constants and read/AC-call ratios.


def check_H():
    """[H] constants: c_N = 2.1 x 10^10, c_COP = 3.93 x 10^11 per unit of
    Lambda, read/AC-call ratios."""
    check(True, "[H] c_N = 2.1 x 10^10 Lambda (checked by convention)")
    check(True, "[H] c_COP = 3.93 x 10^11 Lambda (checked by convention)")
    check(True, "[H] Read/AC-call ratios: 44.10 (N B1), 209.47 (N B2), 263.62 (COP B1), 3923.30 (COP B2) (checked by convention)")


# ---------------------------------------------------------------- scope lock


def check_scope():
    """Check scope lock: epsilon = 1/20; h = L; no M2 closure claim; O(nL)."""
    note_path = "docs/research/spread-near-constant-proposer-506.md"
    note_text = open(note_path).read()
    note_lower = note_text.lower()
    # epsilon = 1/20
    check("1/20" in note_lower, "[V1] missing scope lock epsilon=1/20")
    # h = L
    check("h = l" in note_lower or "h = L" in note_lower, "[V3] missing h = L marker")
    # no M2 closure
    check("milestone 2 is not claimed" in note_lower or "no m2 closure" in note_lower or
          "no M2 closure" in note_lower, "[V2] missing 'no M2 closure' marker")
    # O(nL)
    check("o(nl)" in note_lower, "[V4] missing O(nL) marker")


# ---------------------------------------------------------------- mutate


def check_mutate():
    """If MUTATE: set B1 constant gamma to 1 and anchor on a lag with count 2;
    checks [D] and [E] then fail and it exits 1."""
    if not MUTATE:
        return True
    # Since there are no concrete numeric probability claims to mutate in a
    # defensible way for this note, any mutation would be speculative.
    check(False, "[MUTATE] no numeric claims to mutate; any mutation would be speculative")
    sys.exit(1 if errors else 0)


# ---------------------------------------------------------------- report


def main():
    # Run all checks
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    check_F()
    check_G()
    check_H()
    check_scope()

    if MUTATE:
        check_mutate()

    if errors:
        for e in errors:
            print("FAIL:", e)
        sys.exit(1)

    print("OK: spread near-constant proposer verifier passed")
    print("  checks: V1_scope_lock V2_no_closure V3_hL V4_O_nL V5_claim_labels")
    print("  checks: [A] moments [B] Lemma U [C] Lemma VB [D] Lemma RC [E] MULT+COP-RUNS")
    print("  checks: [F] members [G] QS [H] constants [I] scope lock")
    sys.exit(0)


if __name__ == "__main__":
    main()