import AssemblyP1.Noisy5BLGuardRAM18
import AssemblyP1.Noisy5BLGuardVUM

/-!
# Re-threading `3 <= u`: `RAM18`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

* `sUMYes_runsW_any`: `sUMYes_runsW` at `3 <= u`; its only use of `6 <= u`
  was `umSmallStage_runs`, now `umSmallStage_runs_any`
  (`AssemblyP1/Noisy5BLGuardVUM.lean`).
* `sConj_runsW_any`: `sConj_runsW` at `3 <= u`; it uses `3 <= u` only at
  `sUMYes_runsW_any`.
* `sUMYes_runs_any` / `sConj_runs_any`: strong-gate wrappers at `3 <= u`,
  using `GateFacts.of_gate` (which already takes `3 <= u`).

Same statements, costs (`L (974 n + 7222) + 560`, `L (974 n + 7222) + 669`)
and output bits.  The modules above `Noisy5BLGuardRAM18` still declare
`6 <= u` at the original theorems; E43 stays OPEN.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardVUMChain18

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
open AssemblyP1.Noisy5BLGuardRAM18
open AssemblyP1.Noisy5BLGuardVUM

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- The body after the gate: restore the letter-mean inputs, run it, and on
success run the linear test; the output bit is `umSmallConjOK && smallLinOK`. -/
theorem sUMYes_runsW_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (t1 : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ)
    (hF : GateFacts n L u) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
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
    umSmallStage_runs_any (execBlock sUMRestore t1) g rr cb hn hL2 hu hfits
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
      supLinOK_runsW hn hL0 hL2 (execBlock sLinSetup t2) g rr hF hu h17 B2 rb gb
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

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- **The `(S)` short-circuit assembly.**  From the flat read and genome
regions, the scratch constants `0..4`, the count table and the letter
accumulators, one run of `sConjCode` costs at most
`L (974 n + 7222) + 669` steps and leaves the conjunction bit
`SconjSmall` in `outOK`.  The window start, the accumulator cell `5` and the
letter-mean register inputs are computed by the assembly itself. -/
theorem sConj_runsW_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ)
    (hF : GateFacts n L u) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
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
      sUMYes_runsW_any hn hL0 hL2 t1 g rr cb hF hu h17 B2 rb gb hB2def hGenW hReadW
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

theorem sUMYes_runs_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (t1 : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ)
    (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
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
  sUMYes_runsW_any hn hL0 hL2 t1 g rr cb (GateFacts.of_gate hgate hL2 hu) hu h17 B2 rb gb hB2def hGenW hReadW hin1 hN2 hL2r hU2 hsave1 hCnt1 hAcc1 hcb4 hfits

theorem sConj_runs_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb : ℕ)
    (hgate : gate L u n = true) (hu : 3 ≤ u) (h17 : L ≤ 17) (B2 rb gb : ℕ)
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
  sConj_runsW_any hn hL0 hL2 st g rr cb (GateFacts.of_gate hgate hL2 hu) hu h17 B2 rb gb hB2def hGenW hReadW hin hNr hUr hCntG hcb4 hCnt hAcc hfits

end AssemblyP1.Noisy5BLGuardVUMChain18
