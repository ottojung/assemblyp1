import AssemblyP1.Noisy5BLGuardLayout
import AssemblyP1.Noisy5BLDecoder
import AssemblyP1.Noisy5BLUpperConcentration
import AssemblyP1.Noisy5LowerBoundAssembly

/-!
# The sample-size choice as a design (#506 milestone 3, exactly
`epsilon = 1/20`, E43)

The E43 chain of `AssemblyP1/Noisy5BLGuardLayout.lean` derives the guard's
gate from a feasible sample size `N` (`Feasible5 L L N (2^-u)`) and the
sample-size choice `n >= 2^200 N`.  Both were still inputs.  This module
reduces them:

* **A feasible `N` exists at `B = L`, explicitly.**  The `B = L` upper bound
  of `AssemblyP1/Noisy5BLDecoder.lean`
  (`feasible5_estimator_unconditional`: the §4.4 estimator is a valid
  comparator at `n >= 14000 L (log2(1/delta) + ln L)`) is not used by the
  guard chain yet.  Taking the ceiling of that expression as `sampleSize`,
  `feasible5_sampleSize` proves `Feasible5 L L (sampleSize L delta) delta`
  and `exists_feasible5` proves `exists N, Feasible5 L L N delta` for every
  `2 <= L` and `0 < delta <= 1/8`.  At `B > L` existence is still the
  milestone-2 upper bound and remains open.
* **The sample-size choice becomes a concrete design.**  `guardSample L u`
  is the design "take `2^200` times the explicit feasible sample size at
  `delta = 2^-u`".  At that design the gate (`gate_guardSample`) and
  `GateFacts` (`gateFacts_guardSample`) hold with no sample-size input, and
  the whole guard runs in `803843 (n L + 1)` steps with the correct output
  for every `6 <= u` (`e43_guardSample`).
* **The design is sample-competitive.**  `sampleSize_le_const_mul_Nstar5`
  (and `guardSample_le_const_mul_Nstar5`) bound the design by an explicit
  constant times the minimax threshold `Nstar5`: the design does not buy
  its correctness by an unbounded number of reads.
* **The general-`delta` capstone.**  `e43_global_runsW_all_general`
  composes the general-`delta` gate of `Noisy5BLGuardLayout` with the runtime
  chain in one theorem at `6 <= u`, which is automatic for `delta < 1/8`.

The exact constants are those of the existing modules: `14000` (the decoder
threshold), `15000` (its integer rounding), `2^200` and `2^205` (the guard's
sample-size shifts) and `803843` (the step count).  No `sorry`, `admit` or
`axiom` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardSampleSize

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardPsi (gate gate_eq_true_iff)
open AssemblyP1.Noisy5BLGuardRAM19 (outOK)
open AssemblyP1.Noisy5BLGuardRAM30
  (guardState rbW gbW cbW gBaseW qBaseW bndBaseW)
open AssemblyP1.Noisy5BLGuardRAM45 (globalCode)
open AssemblyP1.Noisy5BLGuardRAM49 (setupCode49)
open AssemblyP1.Noisy5BLGuardExact (psiOK)
open AssemblyP1.Noisy5BLGuardLayout
  (e43_global_runsW_all_layout gate_of_feasible_sample_general
    gateFacts_of_feasible_sample_general)
open AssemblyP1.Noisy5BLGuardGateFromSample
  (gate_of_feasible_sample gateFacts_of_feasible_sample gate_of_sample_bound_53)
open AssemblyP1.Noisy5AdjacentLower (Feasible5 Nstar5)
open AssemblyP1.Noisy5BLDecoder (feasible5_estimator_unconditional)
open AssemblyP1.Noisy5BLUpperConcentration (X_ge_six ceil_14000_le)
open AssemblyP1.Noisy5LowerBoundAssembly
  (feasible5_NstarLB_le Nstar5_NstarLB_le NstarLB)
open AssemblyP1.ResearchQuestions (DNARead)

/-! ## 1. An explicit feasible sample size at `B = L` -/

/-- The explicit sample size `ceil(14000 L (log2(1/delta) + ln L))` of the
`B = L` decoder bound. -/
noncomputable def sampleSize (L : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (14000 * (L : ℝ) *
    (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)))

/-- The sample size is at least the real expression it ceilings. -/
theorem sampleSize_lower (L : ℕ) (δ : ℝ) :
    14000 * (L : ℝ) *
        (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤
      (sampleSize L δ : ℝ) :=
  Nat.le_ceil _

/-- **The explicit feasible sample size.**  The §4.4 estimator is a valid
comparator at `sampleSize L delta`, for every `2 <= L` and
`0 < delta <= 1/8` (`feasible5_estimator_unconditional`, whose uniqueness
input is discharged by the phase reconstruction). -/
theorem feasible5_sampleSize {L : ℕ} (hL : 2 ≤ L) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    Feasible5 L L (sampleSize L δ) δ :=
  feasible5_estimator_unconditional hL δ hδ0 hδ _ (sampleSize_lower L δ)

/-- **Existence of a feasible sample size at `B = L`.**  This is the
"existence of a feasible `N`" input of the E43 chain, proved at `B = L`. -/
theorem exists_feasible5 {L : ℕ} (hL : 2 ≤ L) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    ∃ N, Feasible5 L L N δ :=
  ⟨sampleSize L δ, feasible5_sampleSize hL hδ0 hδ⟩

/-- The integer rounding of the decoder threshold: `sampleSize` is at most
`15000 L (log2(1/delta) + ln L)`. -/
theorem sampleSize_le_upper {L : ℕ} (hL : 2 ≤ L) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    (sampleSize L δ : ℝ) ≤
      15000 * (L : ℝ) *
        (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) := by
  have hX : 6 ≤ (L : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) :=
    X_ge_six L hL δ hδ0 hδ
  have h := ceil_14000_le
    ((L : ℝ) * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ))) hX
  simpa [sampleSize, mul_assoc] using h

/-! ## 2. The sample-size choice at a concrete design -/

/-- The design's sample size: `2^200` times the explicit feasible sample
size at `delta = 2^-u`.  This is the sample-size choice `n >= 2^200 N`
instantiated at `N = sampleSize L (2^-u)` (with equality). -/
noncomputable def guardSample (L u : ℕ) : ℕ :=
  2 ^ 200 * sampleSize L ((1 / 2 : ℝ) ^ u)

/-- `(1/2)^u <= 1/8` for `u >= 3`. -/
theorem pow_half_le_eighth {u : ℕ} (hu : 3 ≤ u) :
    (1 / 2 : ℝ) ^ u ≤ 1 / 8 := by
  calc (1 / 2 : ℝ) ^ u ≤ (1 / 2) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hu
    _ = 1 / 8 := by norm_num

/-- **The gate at the design**, with no sample-size input. -/
theorem gate_guardSample {L u : ℕ} (hL : 2 ≤ L) (hu3 : 3 ≤ u) :
    gate L u (guardSample L u) = true := by
  have hδ : (1 / 2 : ℝ) ^ u ≤ 1 / 8 := pow_half_le_eighth hu3
  have hN : Feasible5 L L (sampleSize L ((1 / 2 : ℝ) ^ u)) ((1 / 2 : ℝ) ^ u) :=
    feasible5_sampleSize hL (by positivity) hδ
  exact gate_of_feasible_sample hL hu3 hN le_rfl

/-- **`GateFacts` at the design**, with no sample-size input. -/
theorem gateFacts_guardSample {L u : ℕ} (hL : 2 ≤ L) (hu3 : 3 ≤ u) :
    GateFacts (guardSample L u) L u := by
  have hδ : (1 / 2 : ℝ) ^ u ≤ 1 / 8 := pow_half_le_eighth hu3
  have hN : Feasible5 L L (sampleSize L ((1 / 2 : ℝ) ^ u)) ((1 / 2 : ℝ) ^ u) :=
    feasible5_sampleSize hL (by positivity) hδ
  exact gateFacts_of_feasible_sample hL hu3 hN le_rfl

/-- **The whole guard at the design.**  For every `2 <= L` and `6 <= u`, the
guard runs from the constructed layout at `n = guardSample L u` in
`K <= 803843 (n L + 1)` steps with the correct output.  No `Feasible5`,
sample-size choice, gate or `GateFacts` input remains. -/
theorem e43_guardSample {L u : ℕ} (hL2 : 2 ≤ L) (hu6 : 6 ≤ u)
    (g : DNARead L) (rr : Fin (guardSample L u) → DNARead L) :
    ∃ t K, Runs (.seq setupCode49 (globalCode (guardSample L u) L))
      (guardState (guardSample L u) L u (2 * 56 ^ (L - 1))
        (rbW (guardSample L u) L u) (gbW (guardSample L u) L u) cbW
        (gBaseW (guardSample L u) L u) (qBaseW (guardSample L u) L)
        (bndBaseW (guardSample L u) L u) g rr) t K ∧
      K ≤ 803843 * (guardSample L u * L + 1) ∧
      regVal t outOK =
        (if psiOK (gateFacts_guardSample hL2 (by omega)).hn0 (by omega) hL2 u g rr
          then 1 else 0) :=
  e43_global_runsW_all_layout (gateFacts_guardSample hL2 (by omega)) hL2
    (by omega) hu6 (gate_guardSample hL2 (by omega))

/-! ## 2b. The least shift `53` -/

/-- `log2(1 / (1/2)^u) = u`. -/
theorem log2_inv_pow_two (u : ℕ) :
    Real.log (1 / (1 / 2 : ℝ) ^ u) / Real.log 2 = u := by
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hhalf : Real.log (1 / 2 : ℝ) = - Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [one_div, Real.log_inv, Real.log_pow, hhalf]
  field_simp

/-- **The sample-size choice at the least shift.**  `n >= 2^53 N` already
implies the gate for every feasible `N` at `delta = 2^-u`: `2^53 10^-8` is
at least the guard's `8 * 10^7` and `2^52 10^-8` is not
(`gate_of_sample_bound_53`, `shift_fiftyTwo_not_enough`).  The `2^200` and
`2^205` of the E43 chain are therefore sufficient but far from least. -/
theorem gate_of_feasible_sample_53 {N n L u : ℕ} (hL : 2 ≤ L)
    (hu : 3 ≤ u)
    (hN : Feasible5 L L N ((1 / 2 : ℝ) ^ u)) (hn : 2 ^ 53 * N ≤ n) :
    gate L u n = true := by
  have hδ0 : 0 < (1 / 2 : ℝ) ^ u := by positivity
  have hδ : (1 / 2 : ℝ) ^ u ≤ 1 / 8 := pow_half_le_eighth hu
  have hlow := AssemblyP1.Noisy5TwoDefectLower.feasible5_full_length_combined
    L N hL ((1 / 2 : ℝ) ^ u) hδ0 hδ hN
  rw [log2_inv_pow_two] at hlow
  apply gate_of_sample_bound_53 hL hu
  have h1 : (2 : ℝ) ^ 53 *
        ((1 / 100000000 : ℝ) * L * ((u : ℝ) + Real.log L)) ≤
      2 ^ 53 * (N : ℝ) :=
    mul_le_mul_of_nonneg_left hlow (by positivity)
  have h2 : (2 : ℝ) ^ 53 * (N : ℝ) ≤ (n : ℝ) := by
    have h' : ((2 ^ 53 * N : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : ((2 ^ 53 * N : ℕ) : ℝ) = (2 : ℝ) ^ 53 * (N : ℝ) := by
      push_cast
      ring
    rwa [hpow] at h'
  linarith

/-! ## 3. Sample competitiveness of the design -/

/-- **The design's sample size is within an explicit constant of
`Nstar5`.**  `sampleSize <= 15000 X` and `Nstar5 >= NstarLB >= 10^-8 X`
with `X = L (log2(1/delta) + ln L)`, so the constant is
`15000 * 10^8`. -/
theorem sampleSize_le_const_mul_Nstar5 {L : ℕ} (hL : 2 ≤ L) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    (hex : ∃ N, Feasible5 L L N δ) :
    (sampleSize L δ : ℝ) ≤
      15000 * 10 ^ 8 * ((Nstar5 L L δ hex : ℕ) : ℝ) := by
  have hupper := sampleSize_le_upper hL hδ0 hδ
  have hlow : (1 / 100000000 : ℝ) * (L : ℝ) *
        (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤
      (Nstar5 L L δ hex : ℝ) :=
    le_trans (le_max_right _ _) (Nstar5_NstarLB_le L L hL le_rfl δ hδ0 hδ hex)
  have hX : (L : ℝ) *
        (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤
      10 ^ 8 * ((Nstar5 L L δ hex : ℕ) : ℝ) := by
    nlinarith [hlow]
  calc (sampleSize L δ : ℝ)
      ≤ 15000 * ((L : ℝ) *
          (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ))) := by
        rw [← mul_assoc]
        exact hupper
    _ ≤ 15000 * (10 ^ 8 * ((Nstar5 L L δ hex : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hX (by norm_num)
    _ = 15000 * 10 ^ 8 * ((Nstar5 L L δ hex : ℕ) : ℝ) := by ring

/-- **The design is sample-competitive.**  `guardSample L u` is at most
`2^200 * 15000 * 10^8` times the minimax threshold `Nstar5` at
`delta = 2^-u`. -/
theorem guardSample_le_const_mul_Nstar5 {L u : ℕ} (hL : 2 ≤ L)
    (hu3 : 3 ≤ u) (hex : ∃ N, Feasible5 L L N ((1 / 2 : ℝ) ^ u)) :
    (guardSample L u : ℝ) ≤
      2 ^ 200 * (15000 * 10 ^ 8) *
        ((Nstar5 L L ((1 / 2 : ℝ) ^ u) hex : ℕ) : ℝ) := by
  have h := sampleSize_le_const_mul_Nstar5 hL (by positivity)
    (pow_half_le_eighth hu3) hex
  have hmain : (2 : ℝ) ^ 200 * (sampleSize L ((1 / 2 : ℝ) ^ u) : ℝ) ≤
      2 ^ 200 * (15000 * 10 ^ 8 *
        ((Nstar5 L L ((1 / 2 : ℝ) ^ u) hex : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have hcast : ((guardSample L u : ℕ) : ℝ) =
      (2 : ℝ) ^ 200 * (sampleSize L ((1 / 2 : ℝ) ^ u) : ℝ) := by
    unfold guardSample
    push_cast
    ring
  rw [hcast]
  calc (2 : ℝ) ^ 200 * (sampleSize L ((1 / 2 : ℝ) ^ u) : ℝ)
      ≤ 2 ^ 200 * (15000 * 10 ^ 8 *
          ((Nstar5 L L ((1 / 2 : ℝ) ^ u) hex : ℕ) : ℝ)) := hmain
    _ = 2 ^ 200 * (15000 * 10 ^ 8) *
          ((Nstar5 L L ((1 / 2 : ℝ) ^ u) hex : ℕ) : ℝ) := by ring

/-! ## 4. The general-`delta` capstone at `6 <= u` -/

/-- **The general-`delta` capstone.**  For `0 < delta < 1/8`, `L <= B`, a
feasible sample size `N` at `delta` and `n >= 2^205 N`, the whole guard
runs from the constructed layout in `K <= 803843 (n L + 1)` steps with the
correct output, at `u = ceil(log2(1/delta)) + 2`.  The hypothesis `6 <= u`
of the runtime chain is automatic here (`delta < 1/8` gives
`log2(1/delta) > 3`, hence `u >= 6`). -/
theorem e43_global_runsW_all_general {B N n L : ℕ} {δ : ℝ}
    (hL2 : 2 ≤ L) (hBL : L ≤ B) (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8)
    (hN : Feasible5 B L N δ) (hn : 2 ^ 205 * N ≤ n)
    (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L))
      (guardState n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)
        (2 * 56 ^ (L - 1))
        (rbW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2))
        (gbW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) cbW
        (gBaseW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2))
        (qBaseW n L)
        (bndBaseW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) g rr) t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK =
        (if psiOK
            (gateFacts_of_feasible_sample_general hL2 hBL hδ0
              (le_of_lt hδ8) hN hn).hn0
            (by omega) hL2
            (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2) g rr
          then 1 else 0) := by
  set t : ℝ := Real.log (1 / δ) / Real.log 2 with ht_def
  set u : ℕ := Nat.ceil t + 2 with hu_def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht3 : (3 : ℝ) < t := by
    rw [ht_def, lt_div_iff₀ hlog2]
    have h8 : (8 : ℝ) < 1 / δ := by
      rw [lt_div_iff₀ hδ0]
      nlinarith
    have hlog8 : Real.log 8 < Real.log (1 / δ) :=
      Real.log_lt_log (by norm_num) h8
    have h8eq : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hu3 : 3 ≤ u := by
    rw [hu_def]
    have h3 : (3 : ℝ) ≤ (Nat.ceil t : ℝ) :=
      le_trans (le_of_lt ht3) (Nat.le_ceil t)
    have h3' : 3 ≤ Nat.ceil t := by exact_mod_cast h3
    omega
  have hu6 : 6 ≤ u := by
    rw [hu_def]
    have hlt : (3 : ℝ) < (Nat.ceil t : ℝ) :=
      lt_of_lt_of_le ht3 (Nat.le_ceil t)
    have h4 : 4 ≤ Nat.ceil t := by
      have : 3 < Nat.ceil t := by exact_mod_cast hlt
      omega
    omega
  exact e43_global_runsW_all_layout
    (gateFacts_of_feasible_sample_general hL2 hBL hδ0 (le_of_lt hδ8) hN hn)
    hL2 hu3 hu6
    (gate_of_feasible_sample_general hL2 hBL hδ0 (le_of_lt hδ8) hN hn)

end AssemblyP1.Noisy5BLGuardSampleSize
