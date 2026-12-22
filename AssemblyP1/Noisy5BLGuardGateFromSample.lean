import AssemblyP1.Noisy5BLGuardPsi
import AssemblyP1.Noisy5BLGuardCost
import AssemblyP1.Noisy5TwoDefectLower
import AssemblyP1.Noisy5AdjacentLower

/-!
# The gate from the read family (#506 milestone 3, exactly `epsilon = 1/20`, E43)

The guard `Psi_U'` of `AssemblyP1.Noisy5BLGuardPsi` starts with the gate
`n >= 10^7 L (u + ceil(log2 L) + 3)` (`gate`).  In the assembled runtime
theorems of the `Noisy5BLGuardRAM` chain the gate is a prepared input
(`hgate : gate L u n = true`, together with `GateFacts n L u`), so E43 - the
`O(nL)` runtime of the guard - is not yet closed on that input.

This module derives the gate from the read family instead of assuming it.
The source note `docs/research/full-read-bl-guard-strong-506.md` Section 5
assumes `n >= 2^200 N*(B,L,2^-u)` and its Section 6 uses
`N*(B,L,2^-u) >= 10^-8 L (u + ln L)` (import (I1)) to conclude that `n` is
above the step-0 gate.  The repository now has that lower bound as a
theorem for the two-defect family at `B = L`,
`AssemblyP1.Noisy5TwoDefectLower.feasible5_full_length_combined`:
from `Feasible5 L L N delta`, `10^-8 L (log2(1/delta) + ln L) <= N`.
Composing it with the sample size `n >= 2^200 N` gives the gate.  The
conversion `u + ceil(log2 L) + 3 <= 8 (u + ln L)` is kernel-checked with
exact constants: `2^53 * 10^-8 >= 8 * 10^7` already suffices, `2^52 * 10^-8`
does not, so the `2^200` of the analysis has a large margin.

What remains prepared is named exactly: the sample size `n >= 2^c N`
(the algorithm's design choice, with `N` a feasible sample size) and the
integer-exponent encoding `delta = 2^-u`.  The sample-complexity lower
bound is not an input: `AssemblyP1.Noisy5LowerBoundAssembly.feasible5_NstarLB_le`
proves the assembled form `NstarLB B L delta <= n` for every `B >= L`
(its second component is `10^-8 L (log2(1/delta) + ln L)`), and
`feasible5_mono` reduces any `B >= L` to the `B = L` case proved here
(`feasible5_full_length_combined`).

No `sorry`, `admit` or `axiom` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardGateFromSample

open AssemblyP1.Noisy5BLGuardPsi

/-- `ceilLog2 L < 2 ln L + 1` for `L >= 2`: by minimality of `Nat.clog`,
`2 ^ (k - 1) < L`, so `(k - 1) ln 2 < ln L` and `ln 2 > 1/2`. -/
theorem ceilLog2_lt_two_log (L : ℕ) (hL : 2 ≤ L) :
    (ceilLog2 L : ℝ) < 2 * Real.log (L : ℝ) + 1 := by
  have hL1 : 1 < L := by omega
  have hkpos : 0 < ceilLog2 L := by
    rw [ceilLog2]
    exact Nat.clog_pos (by norm_num) hL1
  have hk1 : 1 ≤ ceilLog2 L := hkpos
  have hlt : 2 ^ (ceilLog2 L - 1) < L := by
    have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hL1
    rwa [Nat.pred_eq_sub_one] at h
  have hlog : Real.log ((2 : ℝ) ^ (ceilLog2 L - 1)) < Real.log (L : ℝ) := by
    apply Real.log_lt_log (by positivity)
    have h' : ((2 ^ (ceilLog2 L - 1) : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast hlt
    simpa using h'
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hcast : ((ceilLog2 L - 1 : ℕ) : ℝ) = (ceilLog2 L : ℝ) - 1 := by
    rw [Nat.cast_sub hk1]
    norm_num
  have hstep : ((ceilLog2 L : ℝ) - 1) * (1 / 2) < Real.log (L : ℝ) := by
    rw [← hcast]
    have h2 : ((ceilLog2 L - 1 : ℕ) : ℝ) * (1 / 2) ≤
        ((ceilLog2 L - 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hlog2) (Nat.cast_nonneg _)
    linarith
  linarith

/-- The gate's argument is at most `8 (u + ln L)` for `L >= 2`, `u >= 3`. -/
theorem gate_arg_le (L u : ℕ) (hL : 2 ≤ L) (hu : 3 ≤ u) :
    (u : ℝ) + (ceilLog2 L : ℝ) + 3 ≤ 8 * ((u : ℝ) + Real.log (L : ℝ)) := by
  have hk : (ceilLog2 L : ℝ) ≤ 2 * Real.log (L : ℝ) + 1 :=
    le_of_lt (ceilLog2_lt_two_log L hL)
  have hu' : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hlog : 0 ≤ Real.log (L : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  nlinarith

/-- `8 * 10^15 <= 2 ^ c` for every `c >= 53` (pure `Nat`, so exact). -/
theorem eight_e15_le_two_pow (c : ℕ) (hc : 53 ≤ c) : 8 * 10 ^ 15 ≤ 2 ^ c := by
  have h1 : 8 * 10 ^ 15 ≤ 2 ^ 53 := by norm_num
  exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) hc)

/-- The real form of the constant margin: `8 * 10^7 <= 2 ^ c * 10^-8` for
every `c >= 53`. -/
theorem eight_e7_le (c : ℕ) (hc : 53 ≤ c) :
    (8 * 10 ^ 7 : ℝ) ≤ 2 ^ c * (1 / 100000000) := by
  have h := eight_e15_le_two_pow c hc
  have h' : ((8 * 10 ^ 15 : ℕ) : ℝ) ≤ ((2 ^ c : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have hmul : (8000000000000000 : ℝ) * (1 / 100000000) ≤
      (2 : ℝ) ^ c * (1 / 100000000) :=
    mul_le_mul_of_nonneg_right h' (by norm_num)
  have heq : (8000000000000000 : ℝ) * (1 / 100000000) = 8 * 10 ^ 7 := by norm_num
  rwa [heq] at hmul

/-- The margin is sharp: at `c = 52` it fails, so `53` is the least shift. -/
theorem shift_fiftyTwo_not_enough :
    ¬ ((8 * 10 ^ 7 : ℝ) ≤ 2 ^ 52 * (1 / 100000000)) := by
  norm_num

/-- **The gate from a sample-size bound.**  If `n` is at least `2 ^ c` times
the lower-bound expression `10^-8 L (u + ln L)` and `8 * 10^7 <= 2^c 10^-8`,
then the guard's gate holds. -/
theorem gate_of_sample_bound_shift {n L u c : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hc : (8 * 10 ^ 7 : ℝ) ≤ 2 ^ c * (1 / 100000000))
    (h : 2 ^ c * ((1 / 100000000 : ℝ) * L * ((u : ℝ) + Real.log (L : ℝ))) ≤
      (n : ℝ)) :
    gate L u n = true := by
  rw [gate_eq_true_iff]
  have harg := gate_arg_le L u hL hu
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hu0 : (0 : ℝ) ≤ (u : ℝ) + Real.log (L : ℝ) := by
    have h1 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    have h2 : 0 ≤ Real.log (L : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    linarith
  have hx : (0 : ℝ) ≤ (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) := mul_nonneg hL0 hu0
  have hmain : (10 : ℝ) ^ 7 * (L : ℝ) * ((u : ℝ) + (ceilLog2 L : ℝ) + 3) ≤ (n : ℝ) := by
    calc (10 : ℝ) ^ 7 * (L : ℝ) * ((u : ℝ) + (ceilLog2 L : ℝ) + 3)
        ≤ (10 : ℝ) ^ 7 * (L : ℝ) * (8 * ((u : ℝ) + Real.log (L : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = (8 * 10 ^ 7 : ℝ) * ((L : ℝ) * ((u : ℝ) + Real.log (L : ℝ))) := by ring
      _ ≤ (2 ^ c * (1 / 100000000) : ℝ) * ((L : ℝ) * ((u : ℝ) + Real.log (L : ℝ))) :=
          mul_le_mul_of_nonneg_right hc hx
      _ = 2 ^ c * ((1 / 100000000 : ℝ) * L * ((u : ℝ) + Real.log (L : ℝ))) := by ring
      _ ≤ (n : ℝ) := h
  have hcast : ((10 ^ 7 * L * (u + ceilLog2 L + 3) : ℕ) : ℝ) ≤ (n : ℝ) := by
    have h' := hmain
    push_cast at h' ⊢
    norm_num at h' ⊢
    exact h'
  exact_mod_cast hcast

/-- The `c = 200` form used by the analysis (`2^200`): the gate follows from
`n >= 2^200 * 10^-8 L (u + ln L)`. -/
theorem gate_of_sample_bound {n L u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u)
    (h : 2 ^ 200 * ((1 / 100000000 : ℝ) * L * ((u : ℝ) + Real.log (L : ℝ))) ≤
      (n : ℝ)) :
    gate L u n = true :=
  gate_of_sample_bound_shift hL hu (eight_e7_le 200 (by norm_num)) h

/-- The same at the least shift `53`: `n >= 2^53 * 10^-8 L (u + ln L)`
already implies the gate. -/
theorem gate_of_sample_bound_53 {n L u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u)
    (h : 2 ^ 53 * ((1 / 100000000 : ℝ) * L * ((u : ℝ) + Real.log (L : ℝ))) ≤
      (n : ℝ)) :
    gate L u n = true :=
  gate_of_sample_bound_shift hL hu (eight_e7_le 53 le_rfl) h

/-- **The gate from the read family.**  For `L >= 2`, `u >= 3`, a feasible
sample size `N` at error `delta = 2^-u` (`Feasible5 L L N (2^-u)`) and an
actual sample size `n >= 2^200 N`, the guard's gate holds.  The statistical
input is the kernel-checked two-defect lower bound
`feasible5_full_length_combined`; the remaining input is the sample-size
choice `n >= 2^200 N`. -/
theorem gate_of_feasible_sample {N n L u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hN : AssemblyP1.Noisy5AdjacentLower.Feasible5 L L N ((1 / 2 : ℝ) ^ u))
    (hn : 2 ^ 200 * N ≤ n) :
    gate L u n = true := by
  have hδ0 : 0 < (1 / 2 : ℝ) ^ u := by positivity
  have hδ : (1 / 2 : ℝ) ^ u ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ u ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hu
      _ = 1 / 8 := by norm_num
  have hlow := AssemblyP1.Noisy5TwoDefectLower.feasible5_full_length_combined
    L N hL ((1 / 2 : ℝ) ^ u) hδ0 hδ hN
  have ht : Real.log (1 / ((1 / 2 : ℝ) ^ u)) / Real.log 2 = (u : ℝ) := by
    have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [one_div, Real.log_inv, Real.log_pow]
    have hhalf : Real.log (1 / 2 : ℝ) = - Real.log 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hhalf]
    field_simp
  rw [ht] at hlow
  apply gate_of_sample_bound hL hu
  have hN' : (2 : ℝ) ^ 200 *
        ((1 / 100000000 : ℝ) * L * ((u : ℝ) + Real.log (L : ℝ))) ≤
      (2 : ℝ) ^ 200 * (N : ℝ) :=
    mul_le_mul_of_nonneg_left hlow (by positivity)
  have hn' : (2 : ℝ) ^ 200 * (N : ℝ) ≤ (n : ℝ) := by
    have h := hn
    have h' : ((2 ^ 200 * N : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    have hpow : ((2 ^ 200 * N : ℕ) : ℝ) = (2 : ℝ) ^ 200 * (N : ℝ) := by
      push_cast
      ring
    rwa [hpow] at h'
  linarith

/-- The `Nstar5` form: the gate holds at `n >= 2^200 Nstar5 L L (2^-u)`. -/
theorem gate_of_nstar5 {n L u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hex : ∃ N, AssemblyP1.Noisy5AdjacentLower.Feasible5 L L N ((1 / 2 : ℝ) ^ u))
    (hn : 2 ^ 200 *
      AssemblyP1.Noisy5AdjacentLower.Nstar5 L L ((1 / 2 : ℝ) ^ u) hex ≤ n) :
    gate L u n = true :=
  gate_of_feasible_sample hL hu
    (AssemblyP1.Noisy5AdjacentLower.Nstar5_feasible L L _ hex) hn

/-- **The E43 gate input from the read family.**  Both prepared gate inputs of
the `Noisy5BLGuardRAM` runtime theorems - `gate L u n = true` and
`GateFacts n L u` - follow from a feasible sample size `N` at `2^-u` and the
sample-size choice `n >= 2^200 N`. -/
theorem gateFacts_of_feasible_sample {N n L u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hN : AssemblyP1.Noisy5AdjacentLower.Feasible5 L L N ((1 / 2 : ℝ) ^ u))
    (hn : 2 ^ 200 * N ≤ n) :
    AssemblyP1.Noisy5BLGuardCost.GateFacts n L u :=
  AssemblyP1.Noisy5BLGuardCost.GateFacts.of_gate
    (gate_of_feasible_sample hL hu hN hn) hL hu

/-- **The exact obstruction.**  The sample-complexity lower bound alone does
not imply the gate: at `L = 2`, `u = 6`, `n = 1` the lower-bound expression is
below `n` while the gate is false.  The factor `2^c` of the sample-size
choice is what makes the derivation of `gate_of_sample_bound_shift` work. -/
theorem gate_not_implied_by_lower_alone :
    ∃ L u n : ℕ, 2 ≤ L ∧ 3 ≤ u ∧
      (1 / 100000000 : ℝ) * L * ((u : ℝ) + Real.log L) ≤ (n : ℝ) ∧
      gate L u n = false := by
  refine ⟨2, 6, 1, by norm_num, by norm_num, ?_, ?_⟩
  · have hlog : Real.log (2 : ℝ) < 1 := by
      linarith [Real.log_two_lt_d9]
    have h : (1 / 100000000 : ℝ) * 2 * (6 + Real.log 2) ≤ 1 := by nlinarith
    simpa using h
  · rw [gate_eq_false_iff]
    norm_num [ceilLog2]

end AssemblyP1.Noisy5BLGuardGateFromSample
