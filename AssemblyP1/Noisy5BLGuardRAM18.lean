import AssemblyP1.Noisy5BLGuardRAM17

/-!
# Operational word-RAM refinement of the `(S)` short-circuit assembly
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM17.lean` closed the loop over the `L` window
starts of the `(S)` linear test: `supLinOK_runs` leaves the accumulator bit
`smallLinOK` in the scratch cell `5` in at most `L (974 n + 7222) + 5`
steps.  `AssemblyP1/Noisy5BLGuardRAM11.lean` refined the other two `(S)`
conjuncts: `gateSmallCode_runs` (the gate bit in `rOK`, cost
`10 * Nat.clog 2 L + 53`) and `umSmallStage_runs` (the `UMsmall` bit in
`rOKU`, cost `519`).

This module assembles the three stages into one short-circuit `Runs`:

* `sConjCode` branches on the gate bit, runs the letter-mean stage only on
  success, then runs the linear test only on the second success, and leaves
  the conjunction bit in `outOK`;
* the linear test's prepared inputs (`sP = 0`, the accumulator cell `5 = 1`)
  and the `UM` stage's clobbered register inputs (`cntG`, `sumBase`,
  `sqBase`, `one`) are re-established by the assembly itself, not assumed;
* `sConj_runs`: one `Runs` of `sConjCode` with an explicit cost
  `L (974 n + 7222) + 669` (so `O(nL)` at `L <= 17`) and output bit
  `smallConjOK` (`= gateSmall && umSmallConjOK && smallLinOK`).

The whole-guard assembly is still open; E43 remains OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM18

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (encode_inj encode_ne ReadsFlat CntMem AccMem regVal_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  bin_lt_val bin_eq_val regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all
  VumFits)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ regVal_carry runs_frame_val clogLoop
  clogLoop_runs ClogInv clogBody clogLoop_preserves gateFinish)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM6 (memSafeCode memSafeCode_block)
open AssemblyP1.Noisy5BLGuardRAM12 (linD linT linDen linPass smallOK_eq_linPass linPass_bit)
open AssemblyP1.Noisy5BLGuardQ7 (Kmer suppSmall countSmall Bsmall mem_suppSmall
  countSmall_pos_of_mem gateSmall SconjSmall)
open AssemblyP1.Noisy5BLGuardExact (smallOK smallLinOK smallConjOK smallConjOK_iff
  umSmallConjOK umSmallConjOK_iff letterSum letterSqSum)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanScoreWidth
open AssemblyP1.OrientedRigidity (nodeWindow)
open AssemblyP1.Noisy5BLGuardRAM15
open AssemblyP1.Noisy5BLGuardRAM16
open AssemblyP1.Noisy5BLGuardRAM17
open AssemblyP1.Noisy5BLGuardRAM11
open AssemblyP1.Noisy5BLGuardRAM2 (vumPre vumLoop vumBody readCode vCode umCode umSeg1 umSeg2
  vSeg1 vSeg2 vSeg3 vSeg4 readCode_preserves vCode_preserves
  umSeg1_preserves umSeg2_preserves vSeg1_preserves vSeg2_preserves vSeg3_preserves
  vSeg4_preserves rOKU rT1 rT2 rDenV2 readStep vStep1 vStep2 vStep3 vStep4 umStep1 umStep2)

/-! ## 1. Register aliases -/

/-- The gate stage's output register (`Noisy5BLGuardRAM4.rOK = 3`). -/
abbrev gOK : Reg := AssemblyP1.Noisy5BLGuardRAM4.rOK
/-- The final output register of the `(S)` assembly (`Noisy5BLGuardRAM.rOK = 12`). -/
abbrev outOK : Reg := AssemblyP1.Noisy5BLGuardRAM.rOK
/-- A register preserved by the gate stage, used to carry the count-table base. -/
abbrev rSave : Reg := AssemblyP1.Noisy5BLGuardRAM4.rThree

/-! ## 2. The assembly -/

/-- Save the `UM` count-table base in a register the gate preserves. -/
def sStash : List Instr := [.mov rSave uCntG]

/-- Restore the `UM` stage's clobbered register inputs and recompute the two
letter-table bases from `n` and `L`. -/
def sUMRestore : List Instr :=
  [.mov uCntG rSave,
   .bin .mul rT1 uN uL,
   .imm rT2 4,
   .bin .add uSumBase rT1 rT2,
   .imm rT2 8,
   .bin .add uSqBase rT1 rT2,
   .imm uOne 1,
   .bin .sub uV uV uOne]

/-- The letter-mean stage exactly as in `umSmallStage_runs`. -/
def umStageCode : Code := .seq (block vumPre) vumLoop

/-- Prepare the linear test: window start `0`, constant `1`, accumulator
cell `5 := 1`. -/
def sLinSetup : List Instr := [.imm sP 0, .imm sOne 1, .imm rA18 5, .store rA18 sOne]

/-- Read the linear-test bit back into the output register. -/
def sOut : List Instr := [.imm rA18 5, .load outOK rA18]

/-- The body run when the linear test is reached: prepare, run, read back. -/
def sLinBranch : Code := .seq (block sLinSetup) (.seq supLinCode (block sOut))

/-- The branch on the `UMsmall` bit: run the linear test on success, and
clear the output register on failure. -/
def sUMBranch : Code := .branch uOKU sLinBranch (block [.imm outOK 0])

/-- The body run when the gate succeeds: restore the `UM` inputs, run the
letter-mean stage, then branch on its bit. -/
def sUMYes : Code := .seq (block sUMRestore) (.seq umStageCode sUMBranch)

/-- The `(S)` assembly: stash the count base, run the gate, and on success
run the letter-mean stage and (short-circuited) the linear test. -/
def sConjCode : Code := .seq (block sStash) (.seq gateSmallCode (.branch gOK sUMYes (block [.imm outOK 0])))

theorem sStash_length : sStash.length = 1 := rfl
theorem sUMRestore_length : sUMRestore.length = 8 := rfl
theorem sLinSetup_length : sLinSetup.length = 4 := rfl
theorem sOut_length : sOut.length = 2 := rfl

/-! ## 3. Framing the gate stage -/

/-- The gate stage preserves the registers `0`, `1`, `2` and `7` (it writes
only `3,4,5,6,8,9,10,12,13,14,15,16,17,18,19,20,21,22`). -/
theorem gateSmall_preserves {r : Reg} (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 7) :
    preserves r gateSmallCode := by
  rcases hr with rfl | rfl | rfl | rfl
  all_goals
    unfold gateSmallCode
    refine ⟨preserves_block _ gateSmallSetup (preserves_of_all (by decide)), ?_,
      preserves_block _ gateSmallPrep (preserves_of_all (by decide)),
      preserves_block _ gateFinish (preserves_of_all (by decide))⟩
    exact clogLoop_preserves _ (by decide)

/-- The gate stage stores nothing. -/
theorem gateSmall_memSafe : memSafeCode gateSmallCode := by
  unfold gateSmallCode
  refine ⟨memSafeCode_block (by decide), ?_, memSafeCode_block (by decide),
    memSafeCode_block (by decide)⟩
  show memSafeCode (block clogBody)
  exact memSafeCode_block (by decide)

/-! ## 4. Framing the letter-mean stage -/

/-- The letter-mean stage stores nothing. -/
theorem umStage_memSafe : memSafeCode umStageCode := by
  unfold umStageCode vumLoop vumBody vCode umCode readCode vSeg1 vSeg2 vSeg3 vSeg4
    umSeg1 umSeg2
  exact ⟨memSafeCode_block (is := vumPre) (by decide),
    ⟨memSafeCode_block (is := readStep) (by decide),
     ⟨⟨memSafeCode_block (is := vStep1) (by decide),
       ⟨memSafeCode_block (is := vStep2) (by decide),
        ⟨memSafeCode_block (is := vStep3) (by decide),
         memSafeCode_block (is := vStep4) (by decide)⟩⟩⟩,
      ⟨memSafeCode_block (is := umStep1) (by decide),
       memSafeCode_block (is := umStep2) (by decide)⟩⟩⟩⟩

/-- The letter-mean stage preserves the read length register `1`. -/
theorem umStage_preserves_one : preserves 1 umStageCode := by
  unfold umStageCode vumLoop vumBody vCode umCode
  refine ⟨preserves_block 1 vumPre (preserves_of_all (by decide)), ?_, ?_, ?_⟩
  · exact readCode_preserves (r := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨vSeg1_preserves (r := 1) (by decide) (by decide) (by decide),
      vSeg2_preserves (r := 1) (by decide) (by decide) (by decide),
      vSeg3_preserves (r := 1) (by decide) (by decide) (by decide),
      vSeg4_preserves (r := 1) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨umSeg1_preserves (r := 1) (by decide) (by decide) (by decide) (by decide) (by decide),
      umSeg2_preserves (r := 1) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! ## 5. Word fits -/

theorem nL_add_four_lt_width (n L : ℕ) (hL : 2 ≤ L) : n * L + 4 < 2 ^ width n L := by
  have h := nL_le_word n L
  have h2 : n * L + 4 ≤ n * L + L + 2 := by omega
  exact lt_of_le_of_lt h2
    (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by unfold width; omega)))

theorem nL_lt_width (n L : ℕ) (hL : 2 ≤ L) : n * L < 2 ^ width n L :=
  lt_of_le_of_lt (Nat.le_add_right _ 4) (nL_add_four_lt_width n L hL)

theorem nL_add_eight_lt_width (n L : ℕ) (hn : 1 ≤ n) (hL : 2 ≤ L) : n * L + 8 < 2 ^ width n L := by
  have hx : 2 * (n * L + L + 2) < 2 ^ W n L := by
    have hb : 1 < 2 := by norm_num
    have h1 : n * L + L + 2 < 2 ^ (Nat.log 2 (n * L + L + 2)).succ :=
      Nat.lt_pow_succ_log_self hb _
    have h2 : 2 * (n * L + L + 2) < 2 * 2 ^ (Nat.log 2 (n * L + L + 2)).succ :=
      Nat.mul_lt_mul_of_pos_left h1 (by norm_num)
    have h3 : 2 * 2 ^ (Nat.log 2 (n * L + L + 2)).succ ≤ 2 ^ W n L := by
      have h4 : 2 * 2 ^ (Nat.log 2 (n * L + L + 2)).succ =
          2 ^ ((Nat.log 2 (n * L + L + 2)).succ + 1) := by
        rw [Nat.mul_comm, ← pow_succ]
      rw [h4]
      exact Nat.pow_le_pow_right (by norm_num)
        (by unfold W AssemblyP1.CleanTableCost.wordBits; omega)
    exact lt_of_lt_of_le h2 h3
  have h2 : n * L + 8 ≤ 2 * (n * L + L + 2) := by
    have h3 : L ≤ n * L := Nat.le_mul_of_pos_left L hn
    omega
  exact lt_of_le_of_lt h2
    (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by unfold width; omega)))

/-! ## 6. The stash block -/

theorem sStash_runs {L n : ℕ} (st : State (width n L)) :
    Runs (block sStash) st (execBlock sStash st) 3 := by
  have h := block_runs sStash st
  rw [show 2 * sStash.length + 1 = 3 by rw [sStash_length]] at h
  exact h

theorem sStash_save {L n : ℕ} (st : State (width n L)) :
    regVal (execBlock sStash st) rSave = regVal st uCntG := by
  show regVal ((Instr.mov rSave uCntG).exec st) rSave = _
  rw [show (Instr.mov rSave uCntG).exec st = st.put rSave (st.get uCntG) from rfl,
    at_put_same]
  rfl

theorem sStash_memSafe : memSafeCode (block sStash) :=
  memSafeCode_block (by decide)

/-! ## 7. The restore block -/

set_option maxRecDepth 4000 in
/-- The restore block re-establishes the letter-mean stage's clobbered
register inputs: the count base from the saved register, the two letter
table bases from `n * L`, the constant one, and the exponent `u - 1`. -/
theorem sUMRestore_spec {L n u : ℕ} (st : State (width n L)) (hn : 1 ≤ n) (hL2 : 2 ≤ L)
    (hN : regVal st uN = n) (hLr : regVal st uL = L) (hU : regVal st uV = u) :
    regVal (execBlock sUMRestore st) uCntG = regVal st rSave ∧
      regVal (execBlock sUMRestore st) uSumBase = n * L + 4 ∧
      regVal (execBlock sUMRestore st) uSqBase = n * L + 8 ∧
      regVal (execBlock sUMRestore st) uOne = 1 ∧
      regVal (execBlock sUMRestore st) uV = u - 1 := by
  have hlen : sUMRestore.length = 8 := sUMRestore_length
  have ht : sUMRestore.take 8 = sUMRestore := List.take_of_length_le (by rw [hlen])
  have e0 : execBlock (sUMRestore.take 1) st = (Instr.mov uCntG rSave).exec st := by
    rw [execBlock_succ sUMRestore st 0 (by rw [hlen]; omega)]
    rfl
  have e1 : execBlock (sUMRestore.take 2) st =
      (Instr.bin .mul rT1 uN uL).exec (execBlock (sUMRestore.take 1) st) := by
    rw [execBlock_succ sUMRestore st 1 (by rw [hlen]; omega)]
    rfl
  have e2 : execBlock (sUMRestore.take 3) st =
      (Instr.imm rT2 4).exec (execBlock (sUMRestore.take 2) st) := by
    rw [execBlock_succ sUMRestore st 2 (by rw [hlen]; omega)]
    rfl
  have e3 : execBlock (sUMRestore.take 4) st =
      (Instr.bin .add uSumBase rT1 rT2).exec (execBlock (sUMRestore.take 3) st) := by
    rw [execBlock_succ sUMRestore st 3 (by rw [hlen]; omega)]
    rfl
  have e4 : execBlock (sUMRestore.take 5) st =
      (Instr.imm rT2 8).exec (execBlock (sUMRestore.take 4) st) := by
    rw [execBlock_succ sUMRestore st 4 (by rw [hlen]; omega)]
    rfl
  have e5 : execBlock (sUMRestore.take 6) st =
      (Instr.bin .add uSqBase rT1 rT2).exec (execBlock (sUMRestore.take 5) st) := by
    rw [execBlock_succ sUMRestore st 5 (by rw [hlen]; omega)]
    rfl
  have e6 : execBlock (sUMRestore.take 7) st =
      (Instr.imm uOne 1).exec (execBlock (sUMRestore.take 6) st) := by
    rw [execBlock_succ sUMRestore st 6 (by rw [hlen]; omega)]
    rfl
  have e7 : execBlock (sUMRestore.take 8) st =
      (Instr.bin .sub uV uV uOne).exec (execBlock (sUMRestore.take 7) st) := by
    rw [execBlock_succ sUMRestore st 7 (by rw [hlen]; omega)]
    rfl
  -- the count base
  have v0 : regVal (execBlock (sUMRestore.take 1) st) uCntG = regVal st rSave := by
    rw [e0]
    rw [show (Instr.mov uCntG rSave).exec st = st.put uCntG (st.get rSave) from rfl,
      at_put_same]
    rfl
  have c0 : regVal (execBlock (sUMRestore.take 8) st) uCntG = regVal st rSave :=
    regVal_carry sUMRestore st (j := 1) (k := 8) (by omega) v0 (by decide)
  -- the n * L product in rT1
  have hN1 : regVal (execBlock (sUMRestore.take 1) st) uN = n :=
    (regVal_execBlock_of_preserves _ _ uN (preserves_of_all (by decide))).trans hN
  have hL1 : regVal (execBlock (sUMRestore.take 1) st) uL = L :=
    (regVal_execBlock_of_preserves _ _ uL (preserves_of_all (by decide))).trans hLr
  have v1 : regVal (execBlock (sUMRestore.take 2) st) rT1 = n * L := by
    rw [e1]
    exact bin_mul_val _ rT1 uN uL n L hN1 hL1 (nL_lt_width n L hL2)
  have c1 : regVal (execBlock (sUMRestore.take 3) st) rT1 = n * L :=
    regVal_carry sUMRestore st (j := 2) (k := 3) (by omega) v1 (by decide)
  -- the first table base
  have v2 : regVal (execBlock (sUMRestore.take 3) st) rT2 = 4 := by
    rw [e2]
    exact imm_val _ _ _ (lt_pow_width (by norm_num))
  have v3 : regVal (execBlock (sUMRestore.take 4) st) uSumBase = n * L + 4 := by
    rw [e3]
    exact bin_add_val _ uSumBase rT1 rT2 (n * L) 4 c1 v2 (nL_add_four_lt_width n L hL2)
  have c3 : regVal (execBlock (sUMRestore.take 8) st) uSumBase = n * L + 4 :=
    regVal_carry sUMRestore st (j := 4) (k := 8) (by omega) v3 (by decide)
  -- the second table base
  have v4 : regVal (execBlock (sUMRestore.take 5) st) rT2 = 8 := by
    rw [e4]
    exact imm_val _ _ _ (lt_pow_width (by norm_num))
  have c4 : regVal (execBlock (sUMRestore.take 5) st) rT1 = n * L :=
    regVal_carry sUMRestore st (j := 3) (k := 5) (by omega) c1 (by decide)
  have v5 : regVal (execBlock (sUMRestore.take 6) st) uSqBase = n * L + 8 := by
    rw [e5]
    exact bin_add_val _ uSqBase rT1 rT2 (n * L) 8 c4 v4 (nL_add_eight_lt_width n L hn hL2)
  have c5 : regVal (execBlock (sUMRestore.take 8) st) uSqBase = n * L + 8 :=
    regVal_carry sUMRestore st (j := 6) (k := 8) (by omega) v5 (by decide)
  -- the constant one
  have v6 : regVal (execBlock (sUMRestore.take 7) st) uOne = 1 := by
    rw [e6]
    exact imm_val _ _ _ (lt_pow_width (by norm_num))
  have c6 : regVal (execBlock (sUMRestore.take 8) st) uOne = 1 :=
    regVal_carry sUMRestore st (j := 7) (k := 8) (by omega) v6 (by decide)
  -- the exponent u - 1
  have vU7 : regVal (execBlock (sUMRestore.take 7) st) uV = u :=
    regVal_carry sUMRestore st (j := 0) (k := 7) (by omega) hU (by decide)
  have c7 : regVal (execBlock (sUMRestore.take 8) st) uV = u - 1 := by
    rw [e7]
    exact bin_sub_val _ uV uV uOne u 1 vU7 c6
  rw [← ht]
  exact ⟨c0, c3, c5, c6, c7⟩

/-! ## 8. The linear-test setup and output blocks -/

theorem sLinSetup_pre_memVal {L n : ℕ} (st : State (width n L)) (β : ℕ) :
    memVal (execBlock (sLinSetup.take 3) st) β = memVal st β :=
  memVal_congr (mem_execBlock_of_all _ _ (by decide))

theorem sLinSetup_pre_One {L n : ℕ} (st : State (width n L)) :
    regVal (execBlock (sLinSetup.take 3) st) sOne = 1 := by
  have e1 : execBlock (sLinSetup.take 2) st =
      (Instr.imm sOne 1).exec (execBlock (sLinSetup.take 1) st) := by
    rw [execBlock_succ sLinSetup st 1 (by rw [sLinSetup_length]; omega)]
    rfl
  have v1 : regVal (execBlock (sLinSetup.take 2) st) sOne = 1 := by
    rw [e1]
    exact imm_val _ _ _ (lt_pow_width (by norm_num))
  exact regVal_carry sLinSetup st (j := 2) (k := 3) (by omega) v1 (by decide)

theorem sLinSetup_pre_A18 {L n : ℕ} (st : State (width n L)) :
    regVal (execBlock (sLinSetup.take 3) st) rA18 = 5 := by
  have e2 : execBlock (sLinSetup.take 3) st =
      (Instr.imm rA18 5).exec (execBlock (sLinSetup.take 2) st) := by
    rw [execBlock_succ sLinSetup st 2 (by rw [sLinSetup_length]; omega)]
    rfl
  rw [e2]
  exact imm_val _ _ _ (lt_pow_width (by norm_num))

theorem sLinSetup_P {L n : ℕ} (st : State (width n L)) :
    regVal (execBlock sLinSetup st) sP = 0 := by
  have v0 : regVal (execBlock (sLinSetup.take 1) st) sP = 0 := by
    have e0 : execBlock (sLinSetup.take 1) st = (Instr.imm sP 0).exec st := by
      rw [execBlock_succ sLinSetup st 0 (by rw [sLinSetup_length]; omega)]
      rfl
    rw [e0]
    exact imm_val _ _ _ (by positivity)
  have c0 : regVal (execBlock (sLinSetup.take 3) st) sP = 0 :=
    regVal_carry sLinSetup st (j := 1) (k := 3) (by omega) v0 (by decide)
  have e3 : execBlock sLinSetup st = (Instr.store rA18 sOne).exec (execBlock (sLinSetup.take 3) st) := by
    have h := execBlock_succ sLinSetup st 3 (by rw [sLinSetup_length]; omega)
    rwa [show sLinSetup.take (3 + 1) = sLinSetup from List.take_of_length_le (by rw [sLinSetup_length])] at h
  rw [e3]
  exact c0

theorem sLinSetup_mem5 {L n : ℕ} (st : State (width n L)) :
    memVal (execBlock sLinSetup st) 5 = 1 := by
  have e3 : execBlock sLinSetup st = (Instr.store rA18 sOne).exec (execBlock (sLinSetup.take 3) st) := by
    have h := execBlock_succ sLinSetup st 3 (by rw [sLinSetup_length]; omega)
    rwa [show sLinSetup.take (3 + 1) = sLinSetup from List.take_of_length_le (by rw [sLinSetup_length])] at h
  rw [e3]
  exact memVal_store_same _ rA18 sOne 5 1 (sLinSetup_pre_A18 st) (sLinSetup_pre_One st)

/-- The setup block changes the memory only at address `5`. -/
theorem sLinSetup_mem_at {L n addr : ℕ} (st : State (width n L)) (haddr : addr ≠ 5)
    (hadw : addr < 2 ^ width n L) :
    (execBlock sLinSetup st).mem (encode (width n L) addr) =
      st.mem (encode (width n L) addr) := by
  have hα : 5 < 2 ^ width n L := lt_pow_width (by norm_num)
  have hne : encode (width n L) addr ≠ encode (width n L) 5 :=
    encode_ne hadw hα haddr
  have e3 : execBlock sLinSetup st = (Instr.store rA18 sOne).exec (execBlock (sLinSetup.take 3) st) := by
    have h := execBlock_succ sLinSetup st 3 (by rw [sLinSetup_length]; omega)
    rwa [show sLinSetup.take (3 + 1) = sLinSetup from List.take_of_length_le (by rw [sLinSetup_length])] at h
  rw [e3]
  have hA : regVal (execBlock (sLinSetup.take 3) st) rA18 = 5 := sLinSetup_pre_A18 st
  have hO : regVal (execBlock (sLinSetup.take 3) st) sOne = 1 := sLinSetup_pre_One st
  have hAw : 5 < 2 ^ width n L := hα
  have hOw : 1 < 2 ^ width n L := one_lt_pow_width n L
  have hgetA : (execBlock (sLinSetup.take 3) st).get rA18 = encode (width n L) 5 :=
    get_of_regVal _ rA18 5 hA hAw
  have hgetO : (execBlock (sLinSetup.take 3) st).get sOne = encode (width n L) 1 :=
    get_of_regVal _ sOne 1 hO hOw
  show ((execBlock (sLinSetup.take 3) st).write
      ((execBlock (sLinSetup.take 3) st).get rA18)
      ((execBlock (sLinSetup.take 3) st).get sOne)).mem (encode (width n L) addr) = _
  rw [hgetA, hgetO]
  exact CleanRAMMachine.mem_write_other _ _ _ _ hne

theorem sLinSetup_memVal {L n a : ℕ} (st : State (width n L)) (ha : a ≠ 5)
    (haw : a < 2 ^ width n L) :
    memVal (execBlock sLinSetup st) a = memVal st a := by
  unfold memVal
  rw [sLinSetup_mem_at st ha haw]

theorem sLinSetup_SupIn {L n u B2 rb gb : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (st : State (width n L)) (hin : SupIn st L n u B2 rb gb g rr)
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L) :
    SupIn (execBlock sLinSetup st) L n u B2 rb gb g rr := by
  have hL' : regVal (execBlock sLinSetup st) sL = regVal st sL :=
    regVal_execBlock_of_preserves sLinSetup st sL (preserves_of_all (by decide))
  refine ⟨hL'.trans hin.hL, hin.h8r, hin.h8g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    have h1 : rb + a.val * L + b.val < 2 ^ width n L := by
      have ha : a.val < n := a.isLt
      have hb : b.val < L := b.isLt
      have hmul : a.val * L + b.val < n * L := by
        have h1 : a.val * L + b.val < (a.val + 1) * L := by
          rw [Nat.add_mul, one_mul]
          omega
        have h2 : a.val + 1 ≤ n := by omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right L h2)
      omega
    have hne : rb + a.val * L + b.val ≠ 5 := by
      have := hin.h8r
      omega
    exact (sLinSetup_mem_at st hne h1).trans (hin.hReads a b)
  · intro j
    have h1 : gb + j.val < 2 ^ width n L := by
      have := j.isLt
      omega
    have hne : gb + j.val ≠ 5 := by
      have := hin.h8g
      omega
    exact (sLinSetup_mem_at st hne h1).trans (hin.hGenome j)
  · exact (sLinSetup_memVal st (by decide) (lt_pow_width (by norm_num))).trans hin.hN
  · exact (sLinSetup_memVal st (by decide) (lt_pow_width (by norm_num))).trans hin.hU
  · exact (sLinSetup_memVal st (by decide) (lt_pow_width (by norm_num))).trans hin.hB2
  · exact (sLinSetup_memVal st (by decide) (lt_pow_width (by norm_num))).trans hin.hRb
  · exact (sLinSetup_memVal st (by decide) (lt_pow_width (by norm_num))).trans hin.hGb

theorem sOut_runs {L n : ℕ} (st : State (width n L)) :
    Runs (block sOut) st (execBlock sOut st) 5 := by
  have h := block_runs sOut st
  rw [show 2 * sOut.length + 1 = 5 by rw [sOut_length]] at h
  exact h

theorem sOut_val {L n : ℕ} (st : State (width n L)) :
    regVal (execBlock sOut st) outOK = memVal st 5 := by
  have e1 : execBlock sOut st = (Instr.load outOK rA18).exec (execBlock (sOut.take 1) st) := by
    have h := execBlock_succ sOut st 1 (by rw [sOut_length]; omega)
    rwa [show sOut.take (1 + 1) = sOut from List.take_of_length_le (by rw [sOut_length])] at h
  rw [e1]
  have hA : regVal (execBlock (sOut.take 1) st) rA18 = 5 := by
    have e0 : execBlock (sOut.take 1) st = (Instr.imm rA18 5).exec st := by
      rw [execBlock_succ sOut st 0 (by rw [sOut_length]; omega)]
      rfl
    rw [e0]
    exact imm_val _ _ _ (lt_pow_width (by norm_num))
  have hm : memVal (execBlock (sOut.take 1) st) 5 = memVal st 5 :=
    memVal_congr (mem_execBlock_of_all _ _ (by decide))
  exact load_memVal _ outOK rA18 5 (memVal st 5) hA hm (by unfold memVal; exact (st.mem _).isLt)

/-- The `0/1` indicator of a false Bool is `0`. -/
theorem bit_eq_zero_of_eq_false {b : Bool} (h : b = false) :
    (if b = true then (1 : ℕ) else 0) = 0 := by
  rw [h]
  rfl

/-- The `0/1` indicator of a true Bool is `1`. -/
theorem bit_eq_one_of_eq_true {b : Bool} (h : b = true) :
    (if b = true then (1 : ℕ) else 0) = 1 := by
  rw [h]
  rfl

/-! ## 9. The branch on the letter-mean bit -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- The body after the gate: restore the letter-mean inputs, run it, and on
success run the linear test; the output bit is `umSmallConjOK && smallLinOK`. -/
theorem sUMYes_runsW {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (t1 : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ)
    (hF : GateFacts n L u) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin1 : SupIn t1 L n u B2 rb gb g rr)
    (hN2 : regVal t1 uN = n) (hL2r : regVal t1 uL = L) (hU2 : regVal t1 uV = u)
    (hsave1 : regVal t1 rSave = cb)
    (hCnt1 : CntMem t1 cb (fun a => readCount g a))
    (hAcc1 : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hfits : VumFits n L u rr g) :
    ∃ t K, Runs sUMYes t1 t K ∧ K ≤ L * (974 * n + 7222) + 560 ∧
      regVal t outOK =
        (if umSmallConjOK hn hL0 u g rr && smallLinOK hn hL0 hL2 u g rr then 1 else 0) := by
  have hn1 : 1 ≤ n := by omega
  have hrunR : Runs (block sUMRestore) t1 (execBlock sUMRestore t1) 17 := by
    have h := block_runs sUMRestore t1
    rw [show 2 * sUMRestore.length + 1 = 17 by rw [sUMRestore_length]] at h
    exact h
  obtain ⟨hRcnt, hRsum, hRsq, hRone, hRV⟩ := sUMRestore_spec t1 hn1 hL2 hN2 hL2r hU2
  have hN3 : regVal (execBlock sUMRestore t1) uN = n :=
    (regVal_execBlock_of_preserves _ _ uN (preserves_of_all (by decide))).trans hN2
  have hL3 : regVal (execBlock sUMRestore t1) uL = L :=
    (regVal_execBlock_of_preserves _ _ uL (preserves_of_all (by decide))).trans hL2r
  have hmemR : (execBlock sUMRestore t1).mem = t1.mem := mem_execBlock_of_all _ _ (by decide)
  have hCnt3 : CntMem (execBlock sUMRestore t1) cb (fun a => readCount g a) := by
    intro a
    unfold CntMem at hCnt1
    rw [hmemR]
    exact hCnt1 a
  have hAcc3 : AccMem (execBlock sUMRestore t1) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hAcc1
    exact ⟨fun a => by rw [hmemR]; exact hA1 a, fun a => by rw [hmemR]; exact hA2 a⟩
  obtain ⟨t2, hrun2, hOKU2⟩ :=
    umSmallStage_runs (execBlock sUMRestore t1) g rr cb hn hL2 hu6 hfits
      hN3 hL3 hRV hRone hRsum hRsq (hRcnt.trans hsave1) hcb4 hCnt3 hAcc3
  have hmemU : t2.mem = (execBlock sUMRestore t1).mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun2 umStage_memSafe
  have hOKU2v : (t2.get uOKU).val =
      (if umSmallConjOK hn hL0 u g rr then 1 else 0) := hOKU2
  have hLU : regVal t2 sL = L := (runs_frame_val hrun2 umStage_preserves_one).trans hL3
  have hin2 : SupIn t2 L n u B2 rb gb g rr := by
    refine ⟨hLU, hin1.h8r, hin1.h8g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      rw [hmemU, hmemR]
      exact hin1.hReads a b
    · intro j
      rw [hmemU, hmemR]
      exact hin1.hGenome j
    · show (t2.mem (encode (width n L) 0)).val = n
      rw [hmemU, hmemR]
      exact hin1.hN
    · show (t2.mem (encode (width n L) 1)).val = u
      rw [hmemU, hmemR]
      exact hin1.hU
    · show (t2.mem (encode (width n L) 2)).val = B2
      rw [hmemU, hmemR]
      exact hin1.hB2
    · show (t2.mem (encode (width n L) 3)).val = rb
      rw [hmemU, hmemR]
      exact hin1.hRb
    · show (t2.mem (encode (width n L) 4)).val = gb
      rw [hmemU, hmemR]
      exact hin1.hGb
  cases hc : umSmallConjOK hn hL0 u g rr with
  | false =>
    have hOKU0v : (t2.get uOKU).val = 0 :=
      hOKU2v.trans (bit_eq_zero_of_eq_false hc)
    have hrunNo : Runs sUMBranch t2 (execBlock [Instr.imm outOK 0] t2) (1 + 3) :=
      Runs.no hOKU0v (by
        have h := block_runs [Instr.imm outOK 0] t2
        simpa using h)
    refine ⟨_, _, Runs.seq hrunR (Runs.seq hrun2 hrunNo), by omega, ?_⟩
    have hout : regVal (execBlock [Instr.imm outOK 0] t2) outOK = 0 := by
      have h : execBlock [Instr.imm outOK 0] t2 = (Instr.imm outOK 0).exec t2 := rfl
      rw [h]
      exact imm_val _ _ _ (by positivity)
    rw [hout]
    simp
  | true =>
    have hOKU1v : (t2.get uOKU).val = 1 :=
      hOKU2v.trans (bit_eq_one_of_eq_true hc)
    have hrunLS : Runs (block sLinSetup) t2 (execBlock sLinSetup t2) 9 := by
      have h := block_runs sLinSetup t2
      rw [show 2 * sLinSetup.length + 1 = 9 by rw [sLinSetup_length]] at h
      exact h
    have hin3 : SupIn (execBlock sLinSetup t2) L n u B2 rb gb g rr :=
      sLinSetup_SupIn t2 hin2 hGenW hReadW
    have hP0 : regVal (execBlock sLinSetup t2) sP = 0 := sLinSetup_P t2
    have hOK0 : memVal (execBlock sLinSetup t2) 5 = 1 := sLinSetup_mem5 t2
    obtain ⟨t3, K3, hrun3, hK3, hmem3, _hin4⟩ :=
      supLinOK_runsW hn hL0 hL2 (execBlock sLinSetup t2) g rr hF (by omega) h17 B2 rb gb
        hB2def hGenW hReadW hin3 hP0 hOK0
    have hrunO : Runs (block sOut) t3 (execBlock sOut t3) 5 := sOut_runs t3
    have hout : regVal (execBlock sOut t3) outOK = memVal t3 5 := sOut_val t3
    have hrunYes : Runs sUMBranch t2 (execBlock sOut t3)
        (1 + (1 + 9 + (1 + K3 + 5))) :=
      Runs.yes (by rw [hOKU1v]; norm_num) (Runs.seq hrunLS (Runs.seq hrun3 hrunO))
    refine ⟨_, _, Runs.seq hrunR (Runs.seq hrun2 hrunYes), by omega, ?_⟩
    have hbit : regVal (execBlock sOut t3) outOK =
        (if smallLinOK hn hL0 hL2 u g rr then 1 else 0) := hout.trans hmem3
    rw [hbit]
    cases smallLinOK hn hL0 hL2 u g rr <;> rfl

/-! ## 10. The `(S)` assembly -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- **The `(S)` short-circuit assembly.**  From the flat read and genome
regions, the scratch constants `0..4`, the count table and the letter
accumulators, one run of `sConjCode` costs at most
`L (974 n + 7222) + 669` steps and leaves the conjunction bit
`SconjSmall` in `outOK`.  The window start, the accumulator cell `5` and the
letter-mean register inputs are computed by the assembly itself. -/
theorem sConj_runsW {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ)
    (hF : GateFacts n L u) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin : SupIn st L n u B2 rb gb g rr)
    (hNr : regVal st uN = n) (hUr : regVal st uV = u) (hCntG : regVal st uCntG = cb)
    (hcb4 : cb + 4 ≤ 2 ^ (width n L))
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hfits : VumFits n L u rr g) :
    ∃ t K, Runs sConjCode st t K ∧ K ≤ L * (974 * n + 7222) + 669 ∧
      regVal t outOK = (if SconjSmall hL0 hL2 u n g rr then 1 else 0) := by
  have hn1 : 1 ≤ n := by omega
  -- stash the count-table base
  have hrunS : Runs (block sStash) st (execBlock sStash st) 3 := sStash_runs st
  have hsave : regVal (execBlock sStash st) rSave = cb := (sStash_save st).trans hCntG
  have hmemS : (execBlock sStash st).mem = st.mem := mem_execBlock_of_all sStash st (by decide)
  have hN1 : regVal (execBlock sStash st) uN = n :=
    (regVal_execBlock_of_preserves sStash st uN (preserves_of_all (by decide))).trans hNr
  have hL1 : regVal (execBlock sStash st) uL = L :=
    (regVal_execBlock_of_preserves sStash st uL (preserves_of_all (by decide))).trans hin.hL
  have hU1 : regVal (execBlock sStash st) uV = u :=
    (regVal_execBlock_of_preserves sStash st uV (preserves_of_all (by decide))).trans hUr
  -- the gate stage
  obtain ⟨t1, K1, hrun1, hOK1, hK1eq⟩ :=
    gateSmallCode_runs (execBlock sStash st) hn1 hL2 hN1 hL1 hU1
  have hK1 : K1 ≤ 103 := gateSmallCode_cost_le h17 hK1eq
  have hmemG : t1.mem = (execBlock sStash st).mem :=
    AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 gateSmall_memSafe
  have hmemTG : t1.mem = st.mem := hmemG.trans hmemS
  have hN2 : regVal t1 uN = n :=
    (runs_frame_val hrun1 (gateSmall_preserves (r := uN) (by decide))).trans hN1
  have hL2r : regVal t1 uL = L :=
    (runs_frame_val hrun1 (gateSmall_preserves (r := uL) (by decide))).trans hL1
  have hU2 : regVal t1 uV = u :=
    (runs_frame_val hrun1 (gateSmall_preserves (r := uV) (by decide))).trans hU1
  have hSave1 : regVal t1 rSave = cb :=
    (runs_frame_val hrun1 (gateSmall_preserves (r := rSave) (by decide))).trans hsave
  have hin1 : SupIn t1 L n u B2 rb gb g rr := by
    refine ⟨hL2r, hin.h8r, hin.h8g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      rw [hmemTG]
      exact hin.hReads a b
    · intro j
      rw [hmemTG]
      exact hin.hGenome j
    · show (t1.mem (encode (width n L) 0)).val = n
      rw [hmemTG]
      exact hin.hN
    · show (t1.mem (encode (width n L) 1)).val = u
      rw [hmemTG]
      exact hin.hU
    · show (t1.mem (encode (width n L) 2)).val = B2
      rw [hmemTG]
      exact hin.hB2
    · show (t1.mem (encode (width n L) 3)).val = rb
      rw [hmemTG]
      exact hin.hRb
    · show (t1.mem (encode (width n L) 4)).val = gb
      rw [hmemTG]
      exact hin.hGb
  have hCnt1 : CntMem t1 cb (fun a => readCount g a) := by
    intro a
    unfold CntMem at hCnt
    rw [hmemTG]
    exact hCnt a
  have hAcc1 : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hAcc
    exact ⟨fun a => by rw [hmemTG]; exact hA1 a, fun a => by rw [hmemTG]; exact hA2 a⟩
  cases hb : gateSmall L u n with
  | false =>
    have hOK1v : (t1.get gOK).val = 0 :=
      hOK1.trans (bit_eq_zero_of_eq_false hb)
    have hrunNo : Runs (.branch gOK sUMYes (block [Instr.imm outOK 0])) t1
        (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hOK1v (by
        have h := block_runs [Instr.imm outOK 0] t1
        simpa using h)
    have hout : regVal (execBlock [Instr.imm outOK 0] t1) outOK = 0 := by
      have h : execBlock [Instr.imm outOK 0] t1 = (Instr.imm outOK 0).exec t1 := rfl
      rw [h]
      exact imm_val _ _ _ (by positivity)
    refine ⟨_, _, Runs.seq hrunS (Runs.seq hrun1 hrunNo), by omega, ?_⟩
    have hS : ¬ SconjSmall hL0 hL2 u n g rr := by
      intro hc
      have h1 := hc.1
      rw [hb] at h1
      cases h1
    exact hout.trans (ite_eq_right hS).symm
  | true =>
    have hOK1v : (t1.get gOK).val = 1 :=
      hOK1.trans (bit_eq_one_of_eq_true hb)
    obtain ⟨t2, K2, hrun2, hK2, hbit2⟩ :=
      sUMYes_runsW hn hL0 hL2 t1 g rr cb hF hu6 h17 B2 rb gb hB2def hGenW hReadW
        hin1 hN2 hL2r hU2 hSave1 hCnt1 hAcc1 hcb4 hfits
    have hrunYes : Runs (.branch gOK sUMYes (block [Instr.imm outOK 0])) t1 t2 (1 + K2) :=
      Runs.yes (by rw [hOK1v]; norm_num) hrun2
    refine ⟨_, _, Runs.seq hrunS (Runs.seq hrun1 hrunYes), by omega, ?_⟩
    have hconj : (umSmallConjOK hn hL0 u g rr && smallLinOK hn hL0 hL2 u g rr) =
        smallConjOK hn hL0 hL2 u g rr := by
      unfold smallConjOK
      rw [hb]
      rfl
    have hEq : (if umSmallConjOK hn hL0 u g rr && smallLinOK hn hL0 hL2 u g rr then 1 else 0) =
        (if SconjSmall hL0 hL2 u n g rr then 1 else 0) := by
      rw [hconj]
      exact if_eq_if (smallConjOK_iff hn hL0 hL2 u g rr)
    exact hbit2.trans hEq


/-! ## Strong-gate wrappers (statements preserved) -/

theorem sUMYes_runs {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (t1 : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ)
    (hgate : gate L u n = true) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin1 : SupIn t1 L n u B2 rb gb g rr)
    (hN2 : regVal t1 uN = n) (hL2r : regVal t1 uL = L) (hU2 : regVal t1 uV = u)
    (hsave1 : regVal t1 rSave = cb)
    (hCnt1 : CntMem t1 cb (fun a => readCount g a))
    (hAcc1 : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hfits : VumFits n L u rr g) :
    ∃ t K, Runs sUMYes t1 t K ∧ K ≤ L * (974 * n + 7222) + 560 ∧
      regVal t outOK =
        (if umSmallConjOK hn hL0 u g rr && smallLinOK hn hL0 hL2 u g rr then 1 else 0) :=
  sUMYes_runsW hn hL0 hL2 t1 g rr cb (GateFacts.of_gate hgate hL2 (by omega)) hu6 h17 B2 rb gb hB2def hGenW hReadW hin1 hN2 hL2r hU2 hsave1 hCnt1 hAcc1 hcb4 hfits

theorem sConj_runs {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ)
    (hgate : gate L u n = true) (hu6 : 6 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin : SupIn st L n u B2 rb gb g rr)
    (hNr : regVal st uN = n) (hUr : regVal st uV = u) (hCntG : regVal st uCntG = cb)
    (hcb4 : cb + 4 ≤ 2 ^ (width n L))
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hfits : VumFits n L u rr g) :
    ∃ t K, Runs sConjCode st t K ∧ K ≤ L * (974 * n + 7222) + 669 ∧
      regVal t outOK = (if SconjSmall hL0 hL2 u n g rr then 1 else 0) :=
  sConj_runsW hn hL0 hL2 st g rr cb (GateFacts.of_gate hgate hL2 (by omega)) hu6 h17 B2 rb gb hB2def hGenW hReadW hin hNr hUr hCntG hcb4 hCnt hAcc hfits

end AssemblyP1.Noisy5BLGuardRAM18
