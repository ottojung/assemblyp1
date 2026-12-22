import AssemblyP1.Noisy5BLGuardRAM52
import AssemblyP1.Noisy5BLGuardGateFromSample
import AssemblyP1.Noisy5LowerBoundAssembly

/-!
# The input layout `GuardIn20Pre50` is constructible (#506 milestone 3,
exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM50.lean` states the reduced low input layout
`GuardIn20Pre50` as a `Prop` about an arbitrary word-RAM state: registers `0`,
`1` hold `n`, `L`; low cells `1`, `0`, `3`, `4` hold `u`, `n`, `rb`, `gb`; the
read family sits at `rb` and the genome copy at `gb`.

This module constructs it.  The concrete state is `guardState` of
`AssemblyP1/Noisy5BLGuardRAM30.lean` at the canonical addresses
(`rb = rbW n L u`, `gb = gbW n L u`, `cb = cbW`, `gBase = gBaseW n L u`,
`qBase = qBaseW n L`, `bndBase = bndBaseW n L u`): `guardIn20Pre50_at` proves
every field from the already kernel-checked region lemmas of
`AssemblyP1/Noisy5BLGuardRAM32.lean`, and `exists_guardIn20Pre50` bundles it.
The `B2` argument of `guardState` is irrelevant to `GuardIn20Pre50` (cell `2`
is not read); we use `2 * 56 ^ (L - 1)`, the value the setup writes.

Composing with the operational chain removes the layout from the hypotheses
of the whole-guard runtime theorems: `e43_global_runsW_all_layout` is
`e43_global_runsW_all` (`AssemblyP1/Noisy5BLGuardRAM52`) at the constructed
state, and `e43_global_runsW_all_from_sample` also derives the gate and
`GateFacts` from a feasible sample size `N` at `delta = 2^-u` and the
sample-size choice `n >= 2^200 N`
(`AssemblyP1/Noisy5BLGuardGateFromSample`).  The general-`delta` form is
`gate_of_feasible_sample_general` (with `gateFacts_of_feasible_sample_general`):
for any `0 < delta <= 1/8`, any `B >= L` and `n >= 2^205 N`, the gate holds
at `u = ceil(log2(1/delta)) + 2`, using the assembled `NstarLB <= N`
(`AssemblyP1.Noisy5LowerBoundAssembly.feasible5_NstarLB_le`).  The
sample-size choice, the existence of a feasible `N` and the admissibility
`6 <= u` of the exact arithmetic therefore remain the E43 inputs of this
chain; E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardLayout

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardPsi (gate gate_eq_true_iff ceilLog2)
open AssemblyP1.ResearchQuestions (DNARead)
open AssemblyP1.Noisy5BLGuardRAM19 (outOK)
open AssemblyP1.Noisy5BLGuardRAM30
  (guardState guardState_reg_zero guardState_reg_one LayoutW layoutW_facts
    rbW gbW cbW gBaseW qBaseW bndBaseW)
open AssemblyP1.Noisy5BLGuardRAM32
  (memVal_0 memVal_1 memVal_3 memVal_4 reads_at genome_at)
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardExact (psiOK)
open AssemblyP1.Noisy5BLGuardRAM45 (globalCode)
open AssemblyP1.Noisy5BLGuardRAM49 (setupCode49)
open AssemblyP1.Noisy5BLGuardRAM50 (GuardIn20Pre50)
open AssemblyP1.Noisy5BLGuardRAM52 (e43_global_runsW_all)
open AssemblyP1.Noisy5BLGuardGateFromSample
  (gateFacts_of_feasible_sample gate_of_feasible_sample)

/-- **The layout is inhabited.**  At the canonical addresses, `guardState`
satisfies every field of `GuardIn20Pre50`: the two registers, the four low
cells and the two data regions (read family, genome copy). -/
theorem guardIn20Pre50_at {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    {g : DNARead L} {rr : Fin n → DNARead L} :
    GuardIn20Pre50
      (guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
        (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) L n u g rr := by
  have hLa : LayoutW n L u := layoutW_facts hF hL2
  have hL0 : 0 < L := by omega
  have hnL : 0 < n * L := Nat.mul_pos hF.hn0 hL0
  exact
    { hN := guardState_reg_zero hLa.hnW
      hL := guardState_reg_one hLa.hLW
      hU := memVal_1 hLa hnL
      hMem0 := memVal_0 hLa hnL
      hMemRb := memVal_3 hLa hnL
      hMemGb := memVal_4 hLa hnL
      hReads := reads_at hLa hL0
      hGenome := genome_at hLa }

/-- A concrete admissible instance, so `GateFacts` (and hence the layout
construction) is not vacuous: `n = 140000000`, `L = 2`, `u = 3`, where the
gate is `10^7 * 2 * (3 + 1 + 3) <= 140000000`. -/
theorem gateFacts_witness : GateFacts 140000000 2 3 :=
  GateFacts.of_gate (L := 2) (u := 3) (n := 140000000)
    (by decide) (by norm_num) (by norm_num)

/-- **Existence form.**  For every admissible `n`, `L` (`GateFacts n L u`),
every `2 <= L`, every genome read and every read family, some state of the
guard's width satisfies `GuardIn20Pre50`. -/
theorem exists_guardIn20Pre50 {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ st : State (width n L), GuardIn20Pre50 st L n u g rr :=
  ⟨guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr,
    guardIn20Pre50_at hF hL2⟩

/-- **The whole guard at the constructed layout, for every `L`.**  This is
`e43_global_runsW_all` with its last layout hypothesis discharged by
`guardIn20Pre50_at`; the remaining hypotheses are the arithmetic ones
(`GateFacts`, the gate, `3 <= u`, `6 <= u`). -/
theorem e43_global_runsW_all_layout {n L u : ℕ} (hF : GateFacts n L u)
    (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L))
      (guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
        (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK =
        (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) :=
  e43_global_runsW_all hF hL2 hu3 hu6 hgate (guardIn20Pre50_at hF hL2)

/-- **The whole guard from the read family at the constructed layout.**  The
gate and `GateFacts` are derived from a feasible sample size `N` at
`delta = 2^-u` and the sample-size choice `n >= 2^200 N`; the layout is
`guardIn20Pre50_at`.  The remaining E43 inputs of this chain are the
sample-size choice, the existence of a feasible `N` and the arithmetic
admissibility `6 <= u`. -/
theorem e43_global_runsW_all_from_sample {N n L u : ℕ} (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (hN : AssemblyP1.Noisy5AdjacentLower.Feasible5 L L N ((1 / 2 : ℝ) ^ u))
    (hn : 2 ^ 200 * N ≤ n) (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L))
      (guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
        (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK =
        (if psiOK
            (AssemblyP1.Noisy5BLGuardGateFromSample.gateFacts_of_feasible_sample
              hL2 hu3 hN hn).hn0
            (by omega) hL2 u g rr then 1 else 0) :=
  e43_global_runsW_all_layout
    (AssemblyP1.Noisy5BLGuardGateFromSample.gateFacts_of_feasible_sample
      hL2 hu3 hN hn)
    hL2 hu3 hu6
    (AssemblyP1.Noisy5BLGuardGateFromSample.gate_of_feasible_sample
      hL2 hu3 hN hn)

/-! ## The general-`delta` form (`2^205`) -/

/-- **The general-`delta` gate (`2^205`).**  For any `0 < delta <= 1/8`, any
`B >= L` and a feasible sample size `N` at `delta`, `n >= 2^205 N` implies
the gate at the integer exponent `u = ceil(log2(1/delta)) + 2`.  The lower
bound is the assembled `NstarLB <= N` (`feasible5_NstarLB_le`), whose second
component is `10^-8 L (log2(1/delta) + ln L)`; the exponent shift is the
source's `u = ceil(log2(1/delta)) + 2`, and `2^205` is its `25 * 2^200`
budget. -/
theorem gate_of_feasible_sample_general {B N n L : ℕ} {δ : ℝ}
    (hL2 : 2 ≤ L) (hBL : L ≤ B) (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hN : AssemblyP1.Noisy5AdjacentLower.Feasible5 B L N δ)
    (hn : 2 ^ 205 * N ≤ n) :
    gate L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2) n = true := by
  set t : ℝ := Real.log (1 / δ) / Real.log 2 with ht_def
  set u : ℕ := Nat.ceil t + 2 with hu_def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht3 : 3 ≤ t := by
    rw [ht_def, le_div_iff₀ hlog2]
    have h8 : (8 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hlog8 : Real.log 8 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h8
    have h8eq : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith
  have ht0 : 0 ≤ t := le_trans (by norm_num) ht3
  have hu_le : (u : ℝ) ≤ t + 3 := by
    have h := Nat.ceil_lt_add_one ht0 (R := ℝ)
    have hucast : (u : ℝ) = (Nat.ceil t : ℝ) + 2 := by
      rw [hu_def]; push_cast; ring
    linarith
  have hk := AssemblyP1.Noisy5BLGuardGateFromSample.ceilLog2_lt_two_log L hL2
  have hlogL : 0 ≤ Real.log (L : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hlowmax := AssemblyP1.Noisy5LowerBoundAssembly.feasible5_NstarLB_le
    B L N hL2 hBL δ hδ0 hδ8 hN
  have hlow : (1 / 100000000 : ℝ) * (L : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤ (N : ℝ) :=
    le_trans (le_max_right _ _) hlowmax
  have harith : (10 : ℝ) ^ 7 * (t + 2 * Real.log (L : ℝ) + 7) ≤
      2 ^ 205 * (1 / 100000000) * (t + Real.log (L : ℝ)) := by
    have h1 : t + 2 * Real.log (L : ℝ) + 7 ≤ 4 * (t + Real.log (L : ℝ)) := by
      nlinarith
    have h2 : (4 * 10 ^ 7 : ℝ) ≤ 2 ^ 205 * (1 / 100000000) := by norm_num
    have hfac : (0 : ℝ) ≤ t + Real.log (L : ℝ) := by linarith
    calc (10 : ℝ) ^ 7 * (t + 2 * Real.log (L : ℝ) + 7)
        ≤ 10 ^ 7 * (4 * (t + Real.log (L : ℝ))) := by
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 4 * 10 ^ 7 * (t + Real.log (L : ℝ)) := by ring
      _ ≤ 2 ^ 205 * (1 / 100000000) * (t + Real.log (L : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 hfac
  have hmain : (10 : ℝ) ^ 7 * (L : ℝ) *
      ((u : ℝ) + (ceilLog2 L : ℝ) + 3) ≤ (n : ℝ) := by
    have huk : (u : ℝ) + (ceilLog2 L : ℝ) + 3 ≤
        t + 2 * Real.log (L : ℝ) + 7 := by
      linarith
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    calc (10 : ℝ) ^ 7 * (L : ℝ) * ((u : ℝ) + (ceilLog2 L : ℝ) + 3)
        ≤ 10 ^ 7 * (L : ℝ) * (t + 2 * Real.log (L : ℝ) + 7) := by
          exact mul_le_mul_of_nonneg_left huk (by positivity)
      _ = (L : ℝ) * ((10 : ℝ) ^ 7 * (t + 2 * Real.log (L : ℝ) + 7)) := by ring
      _ ≤ (L : ℝ) *
          (2 ^ 205 * (1 / 100000000) * (t + Real.log (L : ℝ))) :=
          mul_le_mul_of_nonneg_left harith hL0
      _ = 2 ^ 205 *
          ((1 / 100000000 : ℝ) * (L : ℝ) * (t + Real.log (L : ℝ))) := by ring
      _ ≤ 2 ^ 205 * (N : ℝ) := by
          exact mul_le_mul_of_nonneg_left hlow (by positivity)
      _ ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast : ((10 ^ 7 * L * (u + ceilLog2 L + 3) : ℕ) : ℝ) ≤ (n : ℝ) := by
    have h' := hmain
    push_cast at h' ⊢
    norm_num at h' ⊢
    exact h'
  have hgate : gate L u n = true :=
    (gate_eq_true_iff L u n).mpr (by exact_mod_cast hcast)
  exact hgate

/-- **`GateFacts` at the general-`delta` exponent.**  The companion of
`gate_of_feasible_sample_general` for the runtime theorems. -/
theorem gateFacts_of_feasible_sample_general {B N n L : ℕ} {δ : ℝ}
    (hL2 : 2 ≤ L) (hBL : L ≤ B) (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hN : AssemblyP1.Noisy5AdjacentLower.Feasible5 B L N δ)
    (hn : 2 ^ 205 * N ≤ n) :
    GateFacts n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2) := by
  set t : ℝ := Real.log (1 / δ) / Real.log 2 with ht_def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht3 : 3 ≤ t := by
    rw [ht_def, le_div_iff₀ hlog2]
    have h8 : (8 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hlog8 : Real.log 8 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h8
    have h8eq : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hu3 : 3 ≤ Nat.ceil t + 2 := by
    have h3 : (3 : ℝ) ≤ t := ht3
    have hle : (3 : ℝ) ≤ (Nat.ceil t : ℝ) := le_trans h3 (Nat.le_ceil t)
    have : 3 ≤ Nat.ceil t := by exact_mod_cast hle
    omega
  exact GateFacts.of_gate
    (gate_of_feasible_sample_general hL2 hBL hδ0 hδ8 hN hn) hL2 hu3

end AssemblyP1.Noisy5BLGuardLayout
