import AssemblyP1.Noisy5BLGuardRAM10

/-!
# Operational word-RAM refinement of the guard's `(S)` gate
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`psiOK`'s `(S)` branch is the small-`L` test `SconjSmall`
(`gateSmall`, `UMsmall`, and `smallLinOK` over `suppSmall`).  This module
refines the first conjunct operationally:

* `gateSmall L u n = decide (10^6 * L * (u + ceilLog2 L + 1) <= n)`;
* the fixed `CleanRAMMachine.Code` `gateSmallCode` performs the bounded
  division chain `q = n / 10^6`, `d = q / L`, the ceil-halving count
  `Nat.clog 2 L` of `AssemblyP1/Noisy5BLGuardRAM4.lean` and the comparison
  `u + Nat.clog 2 L + 1 <= d` by truncated subtraction;
* `gateSmallCode_runs` derives a `Runs` with output bit
  `(if gateSmall L u n then 1 else 0)` and cost `10 * Nat.clog 2 L + 53`;
  on the `(S)` branch (`L <= 17`) this is at most `103`, a constant.

Only the gate conjunct of `(S)` is refined; `UMsmall`, `smallLinOK` and the
short-circuit assembly of the whole guard are not, so E43 stays OPEN.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM11

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val bin_add_val bin_sub_val bin_lt_val)
open AssemblyP1.Noisy5BLGuardRAM4
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall gateSmall_eq_true_iff)
open AssemblyP1.Noisy5BLGuardPsi (ceilLog2)
open AssemblyP1.Noisy5BLGuardRAM (CntMem AccMem)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.ResearchQuestions (DNARead DNA)
open AssemblyP1.Noisy5BLGuardRAM2 (vumPre vumLoop vumPre_runs vumLoop_runs VumFits VumInv)
open AssemblyP1.Noisy5BLGuardExact (umOK umSmallOK umConjOK umSmallConjOK tauUMSq tauUMsmallSq
  umDiff letterSum letterSqSum)
open AssemblyP1.CleanScoreWidth

attribute [local simp] rN rL rU rOK rOne rZero rTwo rTenM rQ rD rF rX rC rCond rT
  rB1 rB2 rB3 rB4 rS rBad

/-! ## 1. The fixed program -/

/-- Setup: the constant `10^6`, the loop constants and the bounded
division chain `q = n / 10^6`, `d = q / L`. -/
def gateSmallSetup : List Instr :=
  [.imm rTenM 1000000,
   .imm rTwo 2,
   .imm rOne 1,
   .imm rZero 0,
   .imm rOK 0,
   .bin .div rQ rN rTenM,
   .bin .div rD rQ rL,
   .mov rX rL,
   .imm rC 0,
   .bin .lt rCond rOne rX]

/-- After the ceil-halving loop: `f = Nat.clog 2 L + 1`, the failure bit
`b1 = (d < f)`, `f = d - (Nat.clog 2 L + 1)`, `b2 = b3 = 0` and `c = u`
for the final decision block. -/
def gateSmallPrep : List Instr :=
  [.imm rT 1,
   .bin .add rF rC rT,
   .bin .lt rB1 rD rF,
   .bin .sub rF rD rF,
   .imm rB2 0,
   .imm rB3 0,
   .mov rC rU]

/-- The fixed `(S)` gate program. -/
def gateSmallCode : Code :=
  .seq (block gateSmallSetup) (.seq clogLoop (.seq (block gateSmallPrep) (block gateFinish)))

theorem gateSmallSetup_length : gateSmallSetup.length = 10 := rfl
theorem gateSmallPrep_length : gateSmallPrep.length = 7 := rfl

/-! ## 2. The arithmetic decision -/

/-- `10^6 L k <= n` is exactly `k <= n / 10^6 / L`. -/
theorem gateSmall_le_iff (L u n : ℕ) (hL : 0 < L) :
    10 ^ 6 * L * (u + Nat.clog 2 L + 1) ≤ n ↔
      u + Nat.clog 2 L + 1 ≤ n / 10 ^ 6 / L := by
  rw [Nat.div_div_eq_div_mul]
  rw [Nat.le_div_iff_mul_le (by positivity : 0 < 10 ^ 6 * L)]
  constructor
  · intro h
    rwa [show (u + Nat.clog 2 L + 1) * (10 ^ 6 * L) =
      10 ^ 6 * L * (u + Nat.clog 2 L + 1) by ring]
  · intro h
    rwa [show 10 ^ 6 * L * (u + Nat.clog 2 L + 1) =
      (u + Nat.clog 2 L + 1) * (10 ^ 6 * L) by ring]

/-- The `gateSmall` decision as the comparison of the fixed program. -/
theorem gateSmall_iff (L u n : ℕ) (hL : 1 ≤ L) :
    gateSmall L u n = true ↔ u + Nat.clog 2 L + 1 ≤ n / 10 ^ 6 / L := by
  rw [gateSmall_eq_true_iff]
  rw [show ceilLog2 L = Nat.clog 2 L from rfl]
  exact gateSmall_le_iff L u n (by omega)

/-- The final decision block on the two failure bits `b1 = (d < c+1)` and
`b4 = (d-(c+1) < u)`: its output is `1` exactly when `u + c + 1 <= d`. -/
theorem finish_small_value (d c u : ℕ) :
    (if (if d < c + 1 then 1 else 0) = 0 ∧ (if d - (c + 1) < u then 1 else 0) = 0
        then 1 else 0) = (if u + c + 1 ≤ d then 1 else 0) := by
  have key : ((if d < c + 1 then 1 else 0) = 0 ∧
      (if d - (c + 1) < u then 1 else 0) = 0) ↔ u + c + 1 ≤ d := by
    constructor
    · intro ⟨e1, e2⟩
      have h1 : ¬ d < c + 1 := by
        intro hc
        rw [ite_eq_left hc] at e1
        omega
      have h2 : ¬ d - (c + 1) < u := by
        intro hc
        rw [ite_eq_left hc] at e2
        omega
      omega
    · intro h
      exact ⟨by rw [ite_eq_right (by omega)], by rw [ite_eq_right (by omega)]⟩
  by_cases h : u + c + 1 ≤ d
  · rw [ite_eq_left (key.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hh => h (key.mp hh)), ite_eq_right h]

/-! ## 3. The setup block -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- The setup block's register effects. -/
theorem gateSmallSetup_spec {n L u : ℕ} (s : State (width n L))
    (hN : regVal s rN = n) (hL : regVal s rL = L) (_hU : regVal s rU = u) :
    regVal (execBlock gateSmallSetup s) rTenM = 10 ^ 6 ∧
      regVal (execBlock gateSmallSetup s) rTwo = 2 ∧
      regVal (execBlock gateSmallSetup s) rOne = 1 ∧
      regVal (execBlock gateSmallSetup s) rZero = 0 ∧
      regVal (execBlock gateSmallSetup s) rOK = 0 ∧
      regVal (execBlock gateSmallSetup s) rQ = n / 10 ^ 6 ∧
      regVal (execBlock gateSmallSetup s) rD = n / 10 ^ 6 / L ∧
      regVal (execBlock gateSmallSetup s) rX = L ∧
      regVal (execBlock gateSmallSetup s) rC = 0 ∧
      regVal (execBlock gateSmallSetup s) rCond = (if 1 < L then 1 else 0) := by
  have hW8 : 8 ≤ W n L := by unfold W AssemblyP1.CleanTableCost.wordBits; omega
  have hw128 : 128 ≤ width n L := by unfold width; omega
  have h1w : 1 < 2 ^ width n L :=
    lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2 ^ 128)
      (Nat.pow_le_pow_right (by norm_num) hw128)
  have h2w : 2 < 2 ^ width n L :=
    lt_of_lt_of_le (by norm_num : (2 : ℕ) < 2 ^ 128)
      (Nat.pow_le_pow_right (by norm_num) hw128)
  have h10w : 10 ^ 6 < 2 ^ width n L :=
    lt_of_lt_of_le (by norm_num : 10 ^ 6 < 2 ^ 128)
      (Nat.pow_le_pow_right (by norm_num) hw128)
  -- step 0: rTenM = 10^6
  have v0 : regVal (execBlock (gateSmallSetup.take 1) s) rTenM = 10 ^ 6 := by
    rw [show execBlock (gateSmallSetup.take 1) s =
      (Instr.imm rTenM 1000000).exec (execBlock (gateSmallSetup.take 0) s) from
        execBlock_succ gateSmallSetup s 0 (by decide)]
    exact imm_val _ _ _ h10w
  -- step 1: rTwo = 2
  have v1 : regVal (execBlock (gateSmallSetup.take 2) s) rTwo = 2 := by
    rw [show execBlock (gateSmallSetup.take 2) s =
      (Instr.imm rTwo 2).exec (execBlock (gateSmallSetup.take 1) s) from
        execBlock_succ gateSmallSetup s 1 (by decide)]
    exact imm_val _ _ _ h2w
  -- step 2: rOne = 1
  have v2 : regVal (execBlock (gateSmallSetup.take 3) s) rOne = 1 := by
    rw [show execBlock (gateSmallSetup.take 3) s =
      (Instr.imm rOne 1).exec (execBlock (gateSmallSetup.take 2) s) from
        execBlock_succ gateSmallSetup s 2 (by decide)]
    exact imm_val _ _ _ h1w
  -- step 3: rZero = 0
  have v3 : regVal (execBlock (gateSmallSetup.take 4) s) rZero = 0 := by
    rw [show execBlock (gateSmallSetup.take 4) s =
      (Instr.imm rZero 0).exec (execBlock (gateSmallSetup.take 3) s) from
        execBlock_succ gateSmallSetup s 3 (by decide)]
    exact imm_val _ _ _ (by positivity)
  -- step 4: rOK = 0
  have v4 : regVal (execBlock (gateSmallSetup.take 5) s) rOK = 0 := by
    rw [show execBlock (gateSmallSetup.take 5) s =
      (Instr.imm rOK 0).exec (execBlock (gateSmallSetup.take 4) s) from
        execBlock_succ gateSmallSetup s 4 (by decide)]
    exact imm_val _ _ _ (by positivity)
  -- step 5: rQ = n / 10^6
  have v5 : regVal (execBlock (gateSmallSetup.take 6) s) rQ = n / 10 ^ 6 := by
    rw [show execBlock (gateSmallSetup.take 6) s =
      (Instr.bin .div rQ rN rTenM).exec (execBlock (gateSmallSetup.take 5) s) from
        execBlock_succ gateSmallSetup s 5 (by decide)]
    exact bin_div_val _ rQ rN rTenM n (10 ^ 6)
      (regVal_carry gateSmallSetup s (j := 0) (k := 5) (by decide) hN (by decide))
      (regVal_carry gateSmallSetup s (j := 1) (k := 5) (by decide) v0 (by decide))
  -- step 6: rD = n / 10^6 / L
  have v6 : regVal (execBlock (gateSmallSetup.take 7) s) rD = n / 10 ^ 6 / L := by
    rw [show execBlock (gateSmallSetup.take 7) s =
      (Instr.bin .div rD rQ rL).exec (execBlock (gateSmallSetup.take 6) s) from
        execBlock_succ gateSmallSetup s 6 (by decide)]
    exact bin_div_val _ rD rQ rL _ _
      (regVal_carry gateSmallSetup s (j := 6) (k := 6) (by decide) v5 (by decide))
      (regVal_carry gateSmallSetup s (j := 0) (k := 6) (by decide) hL (by decide))
  -- step 7: rX = L
  have v7 : regVal (execBlock (gateSmallSetup.take 8) s) rX = L := by
    rw [show execBlock (gateSmallSetup.take 8) s =
      (Instr.mov rX rL).exec (execBlock (gateSmallSetup.take 7) s) from
        execBlock_succ gateSmallSetup s 7 (by decide)]
    rw [mov_val]
    exact regVal_carry gateSmallSetup s (j := 0) (k := 7) (by decide) hL (by decide)
  -- step 8: rC = 0
  have v8 : regVal (execBlock (gateSmallSetup.take 9) s) rC = 0 := by
    rw [show execBlock (gateSmallSetup.take 9) s =
      (Instr.imm rC 0).exec (execBlock (gateSmallSetup.take 8) s) from
        execBlock_succ gateSmallSetup s 8 (by decide)]
    exact imm_val _ _ _ (by positivity)
  -- step 9: rCond = (1 < L)
  have v9 : regVal (execBlock (gateSmallSetup.take 10) s) rCond = (if 1 < L then 1 else 0) := by
    rw [show execBlock (gateSmallSetup.take 10) s =
      (Instr.bin .lt rCond rOne rX).exec (execBlock (gateSmallSetup.take 9) s) from
        execBlock_succ gateSmallSetup s 9 (by decide)]
    rw [bin_lt_val _ rCond rOne rX _ _
      (regVal_carry gateSmallSetup s (j := 3) (k := 9) (by decide) v2 (by decide))
      (regVal_carry gateSmallSetup s (j := 8) (k := 9) (by decide) v7 (by decide)) h1w]
  have ht : gateSmallSetup.take 10 = gateSmallSetup :=
    List.take_of_length_le (by rw [gateSmallSetup_length])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ht]; exact regVal_carry gateSmallSetup s (j := 1) (k := 10) (by decide) v0 (by decide)
  · rw [← ht]; exact regVal_carry gateSmallSetup s (j := 2) (k := 10) (by decide) v1 (by decide)
  · rw [← ht]; exact regVal_carry gateSmallSetup s (j := 3) (k := 10) (by decide) v2 (by decide)
  · rw [← ht]; exact regVal_carry gateSmallSetup s (j := 4) (k := 10) (by decide) v3 (by decide)
  · rw [← ht]; exact regVal_carry gateSmallSetup s (j := 5) (k := 10) (by decide) v4 (by decide)
  · rw [← ht]; exact regVal_carry gateSmallSetup s (j := 6) (k := 10) (by decide) v5 (by decide)
  · rw [← ht]; exact regVal_carry gateSmallSetup s (j := 7) (k := 10) (by decide) v6 (by decide)
  · rw [← ht]; exact regVal_carry gateSmallSetup s (j := 8) (k := 10) (by decide) v7 (by decide)
  · rw [← ht]; exact regVal_carry gateSmallSetup s (j := 9) (k := 10) (by decide) v8 (by decide)
  · rw [← ht] at v9; exact v9

/-! ## 4. The prep block -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- The prep block's register effects. -/
theorem gateSmallPrep_spec {w : ℕ} (s : State w) {c d u : ℕ}
    (hC : regVal s rC = c) (hD : regVal s rD = d) (hU : regVal s rU = u)
    (h1w : 1 < 2 ^ w) (hcw : c + 1 < 2 ^ w) :
    regVal (execBlock gateSmallPrep s) rF = d - (c + 1) ∧
      regVal (execBlock gateSmallPrep s) rB1 = (if d < c + 1 then 1 else 0) ∧
      regVal (execBlock gateSmallPrep s) rB2 = 0 ∧
      regVal (execBlock gateSmallPrep s) rB3 = 0 ∧
      regVal (execBlock gateSmallPrep s) rC = u := by
  -- step 0: rT = 1
  have v0 : regVal (execBlock (gateSmallPrep.take 1) s) rT = 1 := by
    rw [show execBlock (gateSmallPrep.take 1) s =
      (Instr.imm rT 1).exec (execBlock (gateSmallPrep.take 0) s) from
        execBlock_succ gateSmallPrep s 0 (by decide)]
    exact imm_val _ _ _ h1w
  -- step 1: rF = c + 1
  have v1 : regVal (execBlock (gateSmallPrep.take 2) s) rF = c + 1 := by
    rw [show execBlock (gateSmallPrep.take 2) s =
      (Instr.bin .add rF rC rT).exec (execBlock (gateSmallPrep.take 1) s) from
        execBlock_succ gateSmallPrep s 1 (by decide)]
    exact bin_add_val _ rF rC rT c 1
      (regVal_carry gateSmallPrep s (j := 0) (k := 1) (by decide) hC (by decide))
      (regVal_carry gateSmallPrep s (j := 1) (k := 1) (by decide) v0 (by decide)) hcw
  -- step 2: rB1 = (d < c+1)
  have v2 : regVal (execBlock (gateSmallPrep.take 3) s) rB1 =
      (if d < c + 1 then 1 else 0) := by
    rw [show execBlock (gateSmallPrep.take 3) s =
      (Instr.bin .lt rB1 rD rF).exec (execBlock (gateSmallPrep.take 2) s) from
        execBlock_succ gateSmallPrep s 2 (by decide)]
    rw [bin_lt_val _ rB1 rD rF _ _
      (regVal_carry gateSmallPrep s (j := 0) (k := 2) (by decide) hD (by decide))
      (regVal_carry gateSmallPrep s (j := 2) (k := 2) (by decide) v1 (by decide)) h1w]
  -- step 3: rF = d - (c+1)
  have v3 : regVal (execBlock (gateSmallPrep.take 4) s) rF = d - (c + 1) := by
    rw [show execBlock (gateSmallPrep.take 4) s =
      (Instr.bin .sub rF rD rF).exec (execBlock (gateSmallPrep.take 3) s) from
        execBlock_succ gateSmallPrep s 3 (by decide)]
    exact bin_sub_val _ rF rD rF d (c + 1)
      (regVal_carry gateSmallPrep s (j := 0) (k := 3) (by decide) hD (by decide))
      (regVal_carry gateSmallPrep s (j := 2) (k := 3) (by decide) v1 (by decide))
  -- step 4: rB2 = 0
  have v4 : regVal (execBlock (gateSmallPrep.take 5) s) rB2 = 0 := by
    rw [show execBlock (gateSmallPrep.take 5) s =
      (Instr.imm rB2 0).exec (execBlock (gateSmallPrep.take 4) s) from
        execBlock_succ gateSmallPrep s 4 (by decide)]
    exact imm_val _ _ _ (by positivity)
  -- step 5: rB3 = 0
  have v5 : regVal (execBlock (gateSmallPrep.take 6) s) rB3 = 0 := by
    rw [show execBlock (gateSmallPrep.take 6) s =
      (Instr.imm rB3 0).exec (execBlock (gateSmallPrep.take 5) s) from
        execBlock_succ gateSmallPrep s 5 (by decide)]
    exact imm_val _ _ _ (by positivity)
  -- step 6: rC = u
  have v6 : regVal (execBlock (gateSmallPrep.take 7) s) rC = u := by
    rw [show execBlock (gateSmallPrep.take 7) s =
      (Instr.mov rC rU).exec (execBlock (gateSmallPrep.take 6) s) from
        execBlock_succ gateSmallPrep s 6 (by decide)]
    rw [mov_val]
    exact regVal_carry gateSmallPrep s (j := 0) (k := 6) (by decide) hU (by decide)
  have ht : gateSmallPrep.take 7 = gateSmallPrep :=
    List.take_of_length_le (by rw [gateSmallPrep_length])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← ht]; exact regVal_carry gateSmallPrep s (j := 4) (k := 7) (by decide) v3 (by decide)
  · rw [← ht]; exact regVal_carry gateSmallPrep s (j := 3) (k := 7) (by decide) v2 (by decide)
  · rw [← ht]; exact regVal_carry gateSmallPrep s (j := 5) (k := 7) (by decide) v4 (by decide)
  · rw [← ht]; exact regVal_carry gateSmallPrep s (j := 6) (k := 7) (by decide) v5 (by decide)
  · rw [← ht] at v6; exact v6

/-! ## 5. The assembled `(S)` gate stage -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- The whole `(S)` gate stage.  Cost `10 * Nat.clog 2 L + 53`; the output
bit is `gateSmall L u n`, the first conjunct of `SconjSmall`. -/
theorem gateSmallCode_runs {n L u : ℕ} (s : State (width n L))
    (hn : 1 ≤ n) (hL2 : 2 ≤ L)
    (hN : regVal s rN = n) (hL : regVal s rL = L) (hU : regVal s rU = u) :
    ∃ t K, Runs gateSmallCode s t K ∧
      regVal t rOK = (if gateSmall L u n then 1 else 0) ∧
      K = 10 * Nat.clog 2 L + 53 := by
  have hLw : L + 1 < 2 ^ width n L := by
    have h := nL_le_word n L
    have hW : W n L ≤ width n L := by unfold width; omega
    have hL1 : L ≤ n * L := Nat.le_mul_of_pos_left L (by omega)
    have : L + 1 ≤ n * L + L + 2 := by omega
    exact lt_of_le_of_lt this (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hW))
  have h1w : 1 < 2 ^ width n L := by
    have hW8 : 8 ≤ W n L := by unfold W AssemblyP1.CleanTableCost.wordBits; omega
    have hw128 : 128 ≤ width n L := by unfold width; omega
    exact lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2 ^ 128)
      (Nat.pow_le_pow_right (by norm_num) hw128)
  have h4w : 4 < 2 ^ width n L := by
    have hW8 : 8 ≤ W n L := by unfold W AssemblyP1.CleanTableCost.wordBits; omega
    have hw128 : 128 ≤ width n L := by unfold width; omega
    exact lt_of_lt_of_le (by norm_num : (4 : ℕ) < 2 ^ 128)
      (Nat.pow_le_pow_right (by norm_num) hw128)
  obtain ⟨hTenM, hTwo, hOne, hZero, hOK0, hQ, hD, hX, hC, hCond⟩ :=
    gateSmallSetup_spec s hN hL hU
  -- the setup as a `Runs`
  have hsetup : Runs (block gateSmallSetup) s (execBlock gateSmallSetup s) 21 := by
    have h := block_runs gateSmallSetup s
    rw [show 2 * gateSmallSetup.length + 1 = 21 by rw [gateSmallSetup_length]] at h
    exact h
  have hCond' : regVal (execBlock gateSmallSetup s) rCond =
      (if 1 < regVal (execBlock gateSmallSetup s) rX then 1 else 0) := by
    rw [hX]
    exact hCond
  have hClog : ClogInv (execBlock gateSmallSetup s) (Nat.clog 2 L) := by
    refine ⟨hOne, hTwo, by omega, ?_, hCond'⟩
    rw [hC, hX]
    omega
  obtain ⟨t2, K2, hloop, hC2, hK2⟩ :=
    clogLoop_runs (execBlock gateSmallSetup s) (Nat.clog 2 L) h1w
      (by rw [hX]; exact hLw) (by rw [hX]) hClog
  have fD : regVal t2 rD = n / 10 ^ 6 / L :=
    (runs_frame_val hloop (clogLoop_preserves rD (by decide))).trans hD
  have fU : regVal t2 rU = u :=
    (runs_frame_val hloop (clogLoop_preserves rU (by decide))).trans hU
  have fOne : regVal t2 rOne = 1 :=
    (runs_frame_val hloop (clogLoop_preserves rOne (by decide))).trans hOne
  have fZero : regVal t2 rZero = 0 :=
    (runs_frame_val hloop (clogLoop_preserves rZero (by decide))).trans hZero
  have hc1w : Nat.clog 2 L + 1 < 2 ^ width n L := by
    have hcl : Nat.clog 2 L ≤ L :=
      Nat.clog_le_of_le_pow (show L ≤ 2 ^ L from le_of_lt (Nat.lt_two_pow_self (n := L)))
    omega
  obtain ⟨hF, hB1, hB2, hB3, hC3⟩ :=
    gateSmallPrep_spec t2 hC2 fD fU h1w hc1w
  -- the prep as a `Runs`
  have hprep : Runs (block gateSmallPrep) t2 (execBlock gateSmallPrep t2) 15 := by
    have h := block_runs gateSmallPrep t2
    rw [show 2 * gateSmallPrep.length + 1 = 15 by rw [gateSmallPrep_length]] at h
    exact h
  obtain ⟨t4, hfin, hOK⟩ :=
    gateFinish_runs (execBlock gateSmallPrep t2)
      (if n / 10 ^ 6 / L < Nat.clog 2 L + 1 then 1 else 0) 0 0
      (n / 10 ^ 6 / L - (Nat.clog 2 L + 1)) u
      hB1 hB2 hB3 hF hC3 fOne fZero
      (by split_ifs <;> omega) (by norm_num) (by norm_num) h4w h1w
  refine ⟨t4, 1 + 21 + (1 + K2 + (1 + 15 + 13)),
    Runs.seq hsetup (Runs.seq hloop (Runs.seq hprep hfin)), ?_, ?_⟩
  · rw [hOK]
    have hval : (if (if n / 10 ^ 6 / L < Nat.clog 2 L + 1 then 1 else 0) = 0 ∧
        (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧
        (if n / 10 ^ 6 / L - (Nat.clog 2 L + 1) < u then 1 else 0) = 0
        then 1 else 0) = (if gateSmall L u n then 1 else 0) := by
      rw [show (if (if n / 10 ^ 6 / L < Nat.clog 2 L + 1 then 1 else 0) = 0 ∧
          (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧
          (if n / 10 ^ 6 / L - (Nat.clog 2 L + 1) < u then 1 else 0) = 0
          then 1 else 0) =
          (if (if n / 10 ^ 6 / L < Nat.clog 2 L + 1 then 1 else 0) = 0 ∧
          (if n / 10 ^ 6 / L - (Nat.clog 2 L + 1) < u then 1 else 0) = 0
          then 1 else 0) from by simp]
      rw [finish_small_value]
      by_cases h : gateSmall L u n
      · rw [ite_eq_left h]
        rw [ite_eq_left ((gateSmall_iff L u n (by omega)).mp h)]
      · rw [ite_eq_right h]
        rw [ite_eq_right (fun hh => h ((gateSmall_iff L u n (by omega)).mpr hh))]
    exact hval
  · rw [hK2, hX]
    omega

/-- On the `(S)` branch `L <= 17` the stage cost is a constant: at most `103`. -/
theorem gateSmallCode_cost_le {L : ℕ} (hL : L ≤ 17) {K : ℕ}
    (hK : K = 10 * Nat.clog 2 L + 53) : K ≤ 103 := by
  have hcl : Nat.clog 2 L ≤ 5 :=
    Nat.clog_le_of_le_pow (show L ≤ 2 ^ 5 by omega)
  omega

/-- Two `0/1` tests on equivalent propositions agree. -/
theorem if_eq_if {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then 1 else 0) = (if Q then 1 else 0) := by
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

/-! ## 6. The `(S)` letter-mean stage: `UMsmall` on the `(UM)` machine -/

/-- The `(UM)` registers under local names (the `(S)` machine reuses the
same register file). -/
abbrev uN : Reg := AssemblyP1.Noisy5BLGuardRAM.rN
abbrev uL : Reg := AssemblyP1.Noisy5BLGuardRAM.rL
abbrev uV : Reg := AssemblyP1.Noisy5BLGuardRAM2.rV
abbrev uOne : Reg := AssemblyP1.Noisy5BLGuardRAM.rOne
abbrev uSumBase : Reg := AssemblyP1.Noisy5BLGuardRAM.rSumBase
abbrev uSqBase : Reg := AssemblyP1.Noisy5BLGuardRAM.rSqBase
abbrev uCntG : Reg := AssemblyP1.Noisy5BLGuardRAM2.rCntG
abbrev uOKU : Reg := AssemblyP1.Noisy5BLGuardRAM2.rOKU

/-- The `(UM)` decision at exponent `u-3` is exactly the `UMsmall` decision
at exponent `u`: the two threshold fractions have the same numerator and
denominator. -/
theorem umOK_sub_three {L n u : ℕ} (hn : 0 < n) (hL : 0 < L) (hu : 3 ≤ u)
    (g : DNARead L) (r : Fin n → DNARead L) (a : DNA) :
    umOK hn hL (u - 3) g r a = umSmallOK hn hL u g r a := by
  show (umDiff hn hL g r a).absLeSqrt (tauUMSq L n (u - 3) hn hL) =
    (umDiff hn hL g r a).absLeSqrt (tauUMsmallSq L n u hn hL)
  have hfrac : tauUMSq L n (u - 3) hn hL = tauUMsmallSq L n u hn hL := by
    have h1 : ((u - 3 : ℕ) : ℤ) + 3 = (u : ℤ) := by
      omega
    simp only [tauUMSq, tauUMsmallSq, h1]
  rw [hfrac]

/-- The `(UM)` conjunct at exponent `u-3` is the `UMsmall` conjunct at `u`. -/
theorem umConjOK_sub_three {L n u : ℕ} (hn : 0 < n) (hL : 0 < L) (hu : 3 ≤ u)
    (g : DNARead L) (r : Fin n → DNARead L) :
    umConjOK hn hL (u - 3) g r = umSmallConjOK hn hL u g r := by
  have h : (∀ a, umOK hn hL (u - 3) g r a = true) ↔
      ∀ a, umSmallOK hn hL u g r a = true :=
    forall_congr' (fun a => by rw [umOK_sub_three hn hL hu g r a])
  unfold umConjOK umSmallConjOK
  by_cases hp : (∀ a, umOK hn hL (u - 3) g r a = true)
  · rw [decide_eq_true hp, decide_eq_true (h.mp hp)]
  · have hq : ¬ (∀ a, umSmallOK hn hL u g r a = true) := fun hq => hp (h.mpr hq)
    rw [decide_eq_false hp, decide_eq_false hq]

/-- The width requirements of `VumFits` are monotone in the exponent. -/
theorem VumFits_mono {n L u u' : ℕ} {r : Fin n → DNARead L} {g : DNARead L}
    (hu : u' ≤ u) (h : VumFits n L u r g) : VumFits n L u' r g := by
  refine { h with
    h9L3v := ?_, hRHSv := ?_, hRHSu := ?_, h256u3 := ?_ }
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h.h9L3v
  · exact lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) h.hRHSv
  · exact lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) h.hRHSu
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h.h256u3

/-- The `(S)` letter-mean stage: run `(UM)` at exponent `u-3`, i.e.
`UMsmall` at exponent `u`, over the four letters.  Cost `519`. -/
theorem umSmallStage_runs {L n u : ℕ} (s : State (width n L)) (g : DNARead L)
    (r : Fin n → DNARead L) (cb : ℕ) (hn : 0 < n) (hL : 2 ≤ L) (hu : 6 ≤ u)
    (hfits : VumFits n L u r g)
    (hN : regVal s uN = n) (hLr : regVal s uL = L) (hV : regVal s uV = u - 1)
    (hOne : regVal s uOne = 1)
    (hSumB : regVal s uSumBase = n * L + 4) (hSqB : regVal s uSqBase = n * L + 8)
    (hCntG : regVal s uCntG = cb) (hcb4 : cb + 4 ≤ 2 ^ (width n L))
    (hCnt : CntMem s cb (fun a => readCount g a))
    (hAcc : AccMem s (n * L + 4) (n * L + 8) (letterSum r) (letterSqSum r)) :
    ∃ t, Runs (.seq (block vumPre) vumLoop) s t 519 ∧
      regVal t uOKU = (if umSmallConjOK hn (by omega : 0 < L) u g r then 1 else 0) := by
  have hu3 : 3 ≤ u - 3 := by omega
  have hfits' : VumFits n L (u - 3) r g := VumFits_mono (by omega) hfits
  have hV' : regVal s uV = (u - 3) + 2 := by
    rw [show (u - 3) + 2 = u - 1 by omega]
    exact hV
  obtain ⟨t1, hpre, hA2, hOKV1, hOKU1, hinv⟩ :=
    vumPre_runs s g r cb hn hL hu3 hfits' hN hLr hV' hOne hSumB hSqB hCntG hcb4 hCnt hAcc
  obtain ⟨t2, hloop, hOKV2, hOKU2, _, _, _⟩ :=
    vumLoop_runs t1 g r cb hn hL hu3 hfits' hA2 hOKV1 hOKU1 hinv
  refine ⟨t2, Runs.seq hpre hloop, ?_⟩
  have hbit : regVal t2 uOKU =
      (if umConjOK hn (by omega : 0 < L) (u - 3) g r then 1 else 0) := hOKU2
  rw [hbit]
  exact if_eq_if (by rw [umConjOK_sub_three hn (by omega) (by omega) g r])

end AssemblyP1.Noisy5BLGuardRAM11
