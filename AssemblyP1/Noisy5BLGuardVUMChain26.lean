import AssemblyP1.Noisy5BLGuardRAM26
import AssemblyP1.Noisy5BLGuardVUMChain24

/-!
# Re-threading `3 <= u`: `RAM26`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

* `bigCode_runs_any`: `bigCode_runs` with the `6 <= u` hypothesis dropped.
  The remaining `3 <= u` binder (`hu3`) feeds `uWordFits_of_gate` and
  `uStatFits_of_gate` (both take `3 <= u`); the `6 <= u` binder was used
  only at the `lGuard_runsW` call, now `lGuard_runsW_any`
  (`AssemblyP1/Noisy5BLGuardVUMChain24.lean`).  The `(U')` setup, the
  `(U')` decision, the `uOK` branch (`fail_runs` on `uOK = false`) and the
  `psiOK`/`allOK` output identification (`psiOK_big_iff`) are unchanged.

Same cost (`800000 * (n * L + 1)`) and output bit as the original
`bigCode_runs` in `Noisy5BLGuardRAM26`.  The original and the chain above
`Noisy5BLGuardRAM26` still declare `6 <= u`; E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardVUMChain26

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (rN rL rOne rSumBase rSqBase rOK uCode uCode_runs
  uWordFits_of_gate uStatFits_of_gate UWordFits UStatFits uOK_value uLoop_preserves
  uBody_preserves CntMem AccMem regVal_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val mem_execBlock_of_all preserves_of_all)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM11 (if_eq_if)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn memVal memVal_def lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM19 (SB SB_add_lt_width ldList ldList_length ldList_spec
  ldList_preserves rLdTmp outOK failCode fail_runs fail_val GuardIn)
open AssemblyP1.Noisy5BLGuardRAM20 (GuardIn20 GuardIn.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM21 (allOK)
open AssemblyP1.Noisy5BLGuardRAM22 (lGuardCode GuardIn20.of_mem_eq SupIn.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM23 (gateSmall_of_gate)
open AssemblyP1.Noisy5BLGuardRAM24 (psiOK_big_iff)
open AssemblyP1.Noisy5BLGuardPsi (gate gate_eq_true_iff ceilLog2)
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall gateSmall_eq_true_iff)
open AssemblyP1.Noisy5BLGuardExact (psiOK uOK letterSum letterSqSum)
open AssemblyP1.ResearchQuestions (DNARead)
open AssemblyP1.Noisy5BLGuardRAM26
open AssemblyP1.Noisy5BLGuardVUMChain24 (lGuard_runsW_any)

set_option maxHeartbeats 1200000 in
theorem bigCode_runs_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u)
    (hgate : gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20 st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) (h18 : 18 ≤ L) :
    ∃ t K, Runs bigCode st t K ∧ K ≤ 800000 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  have hrun0 : Runs (block (ldList uSetup)) st (execBlock (ldList uSetup) st) 13 := by
    have h := block_runs (ldList uSetup) st
    rw [show 2 * (ldList uSetup).length + 1 = 13 by rw [ldList_length, uSetup_length]] at h
    exact h
  obtain ⟨hOne, hSumB, hSqB, hmem0⟩ := uSetup_spec st hin
  have hN0 : regVal (execBlock (ldList uSetup) st) rN = n :=
    (regVal_of_preserves hrun0
      (ldList_preserves uSetup (r := rN) (by decide) (by decide))).trans hin.hN
  have hL0r : regVal (execBlock (ldList uSetup) st) rL = L :=
    (regVal_of_preserves hrun0
      (ldList_preserves uSetup (r := rL) (by decide) (by decide))).trans hin.hL
  have hAcc0 : AccMem (execBlock (ldList uSetup) st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hin.hAcc
    constructor
    · intro a; rw [hmem0]; exact hA1 a
    · intro a; rw [hmem0]; exact hA2 a
  have wf := uWordFits_of_gate hgate hL2 hu3
  have sf := uStatFits_of_gate hgate hL2 hu3 rr
  obtain ⟨t1, hrunU, hOK1, hmem1⟩ :=
    uCode_runs (execBlock (ldList uSetup) st) rr (n * L + 4) (n * L + 8)
      hN0 hL0r hOne hSumB hSqB hAcc0
      (by have := wf.hlayout; omega) (by have := wf.hlayout; omega)
      wf.h4w wf.hw1 wf.hw2 sf.hsfit sf.hqfit sf.hsqmul sf.hS1 sf.hS2
      sf.hfit1 wf.h180 sf.hfit2 sf.hfit3 sf.hfit4 sf.hfit5 wf.h37 sf.hfit6 sf.hfit7
  have hOK : regVal t1 outOK = (if uOK rr then 1 else 0) := by
    show regVal t1 rOK = (if uOK rr then 1 else 0)
    rw [hOK1]
    exact uOK_value (by omega) rr
  have hN1 : regVal t1 rN = n :=
    (regVal_of_preserves hrunU uCode_preserves_zero_one.1).trans hN0
  have hL1 : regVal t1 rL = L :=
    (regVal_of_preserves hrunU uCode_preserves_zero_one.2).trans hL0r
  have hmem : t1.mem = st.mem := hmem1.trans hmem0
  have hbin1 : GuardIn20 t1 L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20.of_mem_eq hbin hmem hN1 hL1
  have hin1 : GuardIn t1 L n u B2 rb gb cb gBase qbase g rr :=
    GuardIn.of_mem_eq hin hmem hN1 hL1
  have hsup1 : SupIn t1 L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem (hL1.trans hin.hL.symm)
  have hgateS : gateSmall L (u + 34) n = true := gateSmall_at_u34_of_gate hgate hL2
  cases hu : uOK rr with
  | false =>
    have hz : (t1.get outOK).val = 0 := hOK.trans (by simp [hu])
    have hrunB : Runs (.branch rOK lGuardCode failCode) t1
        (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hz (fail_runs t1)
    refine ⟨_, _, Runs.seq hrun0 (Runs.seq hrunU hrunB), by omega, ?_⟩
    rw [fail_val]
    have hpsi : ¬ psiOK hn hL0 hL2 u g rr = true := by
      intro hp
      have := (psiOK_big_iff hn hL0 hL2 u g rr h18).mp hp
      rw [hu] at this
      exact Bool.noConfusion this.2
    rw [ite_eq_right hpsi]
  | true =>
    have ho : (t1.get outOK).val = 1 := hOK.trans (by simp [hu])
    obtain ⟨t2, K, hrunL, hKL, hout⟩ :=
      lGuard_runsW_any hn hL0 hL2 hu3 hgate hgateS t1 g rr hB2def hin1 hbin1 hsup1 hCb1 hUw
    have hrunB : Runs (.branch rOK lGuardCode failCode) t1 t2 (1 + K) :=
      Runs.yes (by rw [ho]; norm_num) hrunL
    refine ⟨t2, 1 + 13 + (1 + 111 + (1 + K)), Runs.seq hrun0 (Runs.seq hrunU hrunB), by omega, ?_⟩
    rw [hout, ite_eq_right (by omega)]
    have hiff : psiOK hn hL0 hL2 u g rr = true ↔ allOK L n u hn hL0 g rr = true := by
      rw [psiOK_big_iff hn hL0 hL2 u g rr h18]
      simp [hu]
    exact (if_eq_if hiff).symm

end AssemblyP1.Noisy5BLGuardVUMChain26
