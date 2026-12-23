import AssemblyP1.Noisy5BLGuardRAM52
import AssemblyP1.Noisy5BLGuardVUMChain33
import AssemblyP1.Noisy5BLGuardVUMChain34
import AssemblyP1.Noisy5BLGuardVUMChain51

/-!
# Re-threading `3 <= u`: the large-`L` chain and the unconditional E43 theorem
of `RAM52` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

* `lGuard_runs_big_any`: consumes `bndGuard_runsW_any`
  (`AssemblyP1/Noisy5BLGuardVUMChain33.lean`).
* `bigCode_runsW52_any`: consumes `lGuard_runs_big_any`; the remaining
  `3 <= u` binder feeds `uWordFits_of_gate` and `uStatFits_of_gate`.
* `e43_runsW52_any`: consumes `smallCode_runsW_any`
  (`AssemblyP1/Noisy5BLGuardVUMChain34.lean`) and `bigCode_runsW52_any`.
* `e43_global_runsW52_any`: the global pipeline at `18 <= L`, consuming
  `e43_runsW52_any`; `b2Code_runs_any` is already `6 <= u`-free.
* `e43_global_runsW52_of_setup_any`: consumes `e43_global_runsW52_any`.
* `e43_global_runsW_all_any`: consumes `e43_global_runsW_small97_any`
  (`AssemblyP1/Noisy5BLGuardVUMChain51.lean`) or
  `e43_global_runsW52_of_setup_any` according to `L <= 97`.

Same statements, costs and output bits as the originals in
`Noisy5BLGuardRAM52`.  The originals still declare `6 <= u`; E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardVUMChain52


open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_mul_val bin_sub_val
  regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all)
open AssemblyP1.Noisy5BLGuardRAM4 (mov_val)
open AssemblyP1.Noisy5BLGuardRAM6 (Runs.mem_eq)
open AssemblyP1.Noisy5BLGuardRAM11 (if_eq_if)
open AssemblyP1.Noisy5BLGuardRAM14 (rL)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def memVal_store_same memVal_store_other
  lt_pow_width one_lt_pow_width SupIn b2_lt_width)
open AssemblyP1.Noisy5BLGuardRAM19 (cellRb cellGb cellN outOK)
open AssemblyP1.Noisy5BLGuardRAM22 (testL17 testL17_runs testL17_val rLt)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width nL_lt_SBw)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardIn20W GuardInW LayoutW cbW qBaseW gBaseW rbW
  gbW bndBaseW guardState layoutW_facts nL_ge le_two_pow)
open AssemblyP1.Noisy5BLGuardRAM33 (lGuardCodeW lGuard_runsW bigCodeW bigCode_runsW
  bndGuard_runsW bndGuardCodeW GuardIn20W.of_mem_eq GuardInW.of_mem_eq uSetupW
  uSetupW_length uSetupW_spec)
open AssemblyP1.Noisy5BLGuardRAM (uCode uCode_runs uWordFits_of_gate uStatFits_of_gate
  uOK_value rN rSumBase rSqBase regVal_of_preserves AccMem ReadsFlat)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM19 (failCode fail_runs fail_val ldList ldList_length
  ldList_preserves)
open AssemblyP1.Noisy5BLGuardRAM26 (uCode_preserves_zero_one)
open AssemblyP1.Noisy5BLGuardRAM21 (allOK)
open AssemblyP1.Noisy5BLGuardRAM34 (e43CodeW e43_runsW smallCodeW smallCode_runsW)
open AssemblyP1.Noisy5BLGuardRAM37 (DataDisj guardIn20W_frame regVal_zero_one_of_runs
  PassFrame readsFlat_frame genomeFlat_frame frame_scratch frame_below_cb accMem_frame
  qTabMem_frame supIn_frame mem_eq_of_memVal_eq)
open AssemblyP1.Noisy5BLGuardRAM39 (letterAccCode letterAcc_runs
  letterPassAt_runs_frame letterSetup letterSetup_runs_of zeroAll zeroAll_runs ldList_runs_of
  dataDisj_layout regVal_zeroAll_of)
open AssemblyP1.Noisy5BLGuardRAM41 (b2Code b2Code_runs b2Code_runs_small rKB rAccB rC56
  rAdr b2Setup b2Body b2Loop b2Store b2Setup_length b2Body_length b2Store_length)
open AssemblyP1.Noisy5BLGuardRAM42 (rG rGptr rGr rGt rU2 rCard qTabMem_iff)
open AssemblyP1.Noisy5BLGuardRAM43 (rQBase rNine qBody qAdv QInv QInv_zero QInv_step
  qTabMem_of_QInv qtab_out qPreCode_runs qPreCode_written_sub qReadAdv_runs
  readsFlat_of_memEqExcept reads_disj_qtab regVal_of_run_frame preserves_of_subset
  MemEqExcept memEqExcept_trans memEqExcept_weaken memEqExcept_refl)
open AssemblyP1.Noisy5BLGuardRAM44 (qTabLoad qTabArith qTabCode qTabLoop qTabCode_runs
  qTab_pre_bundle_runs qTabLoop_aux qTabLoop_runs qBody_runs QInv_frame qTabLoad_runs
  qTabArith_runs)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardRAM45 (GuardInW0 GuardIn20W0 globalCode e43_global_runsW
  preCode pre_cost_bound qTabCode_memEqExcept not_regions_SBw not_regions_low not_gbase_region_of_ge
  not_cb_region_of_ge not_acc_of_ge not_qtab_of_ge not_qtab_of_ge_end not_qtab_low)
open AssemblyP1.Noisy5BLGuardRAM47 (Src valCode cellCode cellValue flat specs offsets
  prepCode prep_runs)
open AssemblyP1.Noisy5BLGuardRAM48 (offsets48 specs48 specs48_fst hOffNe11_48 hOffLe48
  scratch_runs48)
open AssemblyP1.Noisy5BLGuardRAM49 (setupCode49 btCode_runs flat_specs48_length)
open AssemblyP1.Noisy5BLGuardRAM50 (GuardIn20W1 GuardIn20Pre50 setup_runs50 e43_global_runsW1
  e43_global_runsW_small1 of_mem_eq_at_two1 guardIn20W_frame_of1
  letterAcc_reduced_runs1)
open AssemblyP1.Noisy5BLGuardRAM51 (e43_global_runsW_small97)
open AssemblyP1.Noisy5BLGuardRAM36 (preCodeW preCodeW_runs)
open AssemblyP1.Noisy5BLGuardPsi (GQ qGroup qStart qStop gate ceilLog2)
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall)
open AssemblyP1.Noisy5BLGuardRAM26 (gateSmall_at_u34_of_gate)
open AssemblyP1.Noisy5BLGuardRAM24 (psiOK_big_iff)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum psiOK)
open AssemblyP1.CleanRAMRegisterFrame (preserves preservesInstr preserves_block run_frame)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.ResearchQuestions (DNA DNARead)

open AssemblyP1.Noisy5BLGuardRAM52
open AssemblyP1.Noisy5BLGuardVUMChain33 (bndGuard_runsW_any)
open AssemblyP1.Noisy5BLGuardVUMChain34 (smallCode_runsW_any)
open AssemblyP1.Noisy5BLGuardVUMChain51 (e43_global_runsW_small97_any)

theorem lGuard_runs_big_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u)
    (hgate : gate L u n = true) (h18 : 18 ≤ L)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    ∃ t K, Runs (lGuardCodeW n L) st t K ∧ K ≤ 400000 * (n * L + 1) ∧
      regVal t outOK = (if L ≤ 17 then
          (if AssemblyP1.Noisy5BLGuardQ7.SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)
        else (if AssemblyP1.Noisy5BLGuardRAM21.allOK L n u hn hL0 g rr then 1 else 0)) := by
  have hrun0 := testL17_runs st
  have hmem0 : (execBlock testL17 st).mem = st.mem :=
    AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all testL17 st (by decide)
  have hN0 : regVal (execBlock testL17 st) 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 0 (by decide)).trans
      hbin.hN
  have hL0r : regVal (execBlock testL17 st) 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 1 (by decide)).trans
      hbin.hL
  have hbin0 : GuardIn20W (execBlock testL17 st) L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20W.of_mem_eq hbin hmem0 hN0 hL0r
  have hval := testL17_val st
  have hlt : ¬ regVal st 1 < 18 := by rw [hbin.hL]; omega
  have hzero : regVal (execBlock testL17 st) rLt = 0 := by rw [hval, ite_eq_right hlt]
  have hzero' : ((execBlock testL17 st).get rLt).val = 0 := hzero
  obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
    bndGuard_runsW_any hLa hn hL0 hL2 hu3 hgate (execBlock testL17 st) g rr hbin0
  refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.no hzero' hrun1), ?_, ?_⟩
  · have hA : 1 ≤ n * L + 1 := by omega
    omega
  · rw [hout1]
    rw [ite_eq_right (by omega : ¬ L ≤ 17)]

/-- **The large-`L` assembly without any hypothesis on cell `2`.**  This is
`bigCode_runsW` with the `SupIn` and `B2 = 2 * 56 ^ (L - 1)` hypotheses
removed: at `18 <= L` the `(S)` chain is unreachable, so the value of `B2`
is never read. -/

theorem bigCode_runsW52_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (h18 : 18 ≤ L) :
    ∃ t K, Runs (bigCodeW n L) st t K ∧ K ≤ 800000 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  have hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr := hbin.toGuardInW
  have hrun0 : Runs (block (ldList (uSetupW n L))) st
      (execBlock (ldList (uSetupW n L)) st) 13 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (ldList (uSetupW n L)) st
    rw [show 2 * (ldList (uSetupW n L)).length + 1 = 13 by
      rw [ldList_length, uSetupW_length]] at h
    exact h
  obtain ⟨hOne, hSumB, hSqB, hmem0⟩ := uSetupW_spec hLa st hin
  have hN0 : regVal (execBlock (ldList (uSetupW n L)) st) rN = n :=
    (regVal_of_preserves hrun0
      (ldList_preserves (uSetupW n L) (r := rN) (by decide)
        (by simp [uSetupW]; decide))).trans hin.hN
  have hL0r : regVal (execBlock (ldList (uSetupW n L)) st) rL = L :=
    (regVal_of_preserves hrun0
      (ldList_preserves (uSetupW n L) (r := rL) (by decide)
        (by simp [uSetupW]; decide))).trans hin.hL
  have hAcc0 : AccMem (execBlock (ldList (uSetupW n L)) st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hin.hAcc
    constructor
    · intro a; rw [hmem0]; exact hA1 a
    · intro a; rw [hmem0]; exact hA2 a
  have wf := uWordFits_of_gate hgate hL2 hu3
  have sf := uStatFits_of_gate hgate hL2 hu3 rr
  obtain ⟨t1, hrunU, hOK1, hmem1⟩ :=
    uCode_runs (execBlock (ldList (uSetupW n L)) st) rr (n * L + 4) (n * L + 8)
      hN0 hL0r hOne hSumB hSqB hAcc0
      (by have := wf.hlayout; omega) (by have := wf.hlayout; omega)
      wf.h4w wf.hw1 wf.hw2 sf.hsfit sf.hqfit sf.hsqmul sf.hS1 sf.hS2
      sf.hfit1 wf.h180 sf.hfit2 sf.hfit3 sf.hfit4 sf.hfit5 wf.h37 sf.hfit6 sf.hfit7
  have hOK : regVal t1 outOK = (if AssemblyP1.Noisy5BLGuardExact.uOK rr then 1 else 0) := by
    rw [hOK1]
    exact uOK_value (by omega) rr
  have hN1 : regVal t1 rN = n :=
    (regVal_of_preserves hrunU AssemblyP1.Noisy5BLGuardRAM26.uCode_preserves_zero_one.1).trans hN0
  have hL1 : regVal t1 rL = L :=
    (regVal_of_preserves hrunU AssemblyP1.Noisy5BLGuardRAM26.uCode_preserves_zero_one.2).trans hL0r
  have hmem : t1.mem = st.mem := hmem1.trans hmem0
  have hbin1 : GuardIn20W t1 L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20W.of_mem_eq hbin hmem hN1 hL1
  cases hu : AssemblyP1.Noisy5BLGuardExact.uOK rr with
  | false =>
    have hz : (t1.get outOK).val = 0 := hOK.trans (by simp [hu])
    have hrunB : Runs (.branch outOK (lGuardCodeW n L) failCode) t1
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
      lGuard_runs_big_any hLa hn hL0 hL2 hu3 hgate h18 t1 g rr hbin1
    have hrunB : Runs (.branch outOK (lGuardCodeW n L) failCode) t1 t2 (1 + K) :=
      Runs.yes (by rw [ho]; norm_num) hrunL
    refine ⟨t2, 1 + 13 + (1 + 111 + (1 + K)), Runs.seq hrun0 (Runs.seq hrunU hrunB),
      by omega, ?_⟩
    rw [hout, ite_eq_right (by omega)]
    have hiff : psiOK hn hL0 hL2 u g rr = true ↔
        allOK L n u hn hL0 g rr = true := by
      rw [psiOK_big_iff hn hL0 hL2 u g rr h18]
      simp [hu]
    exact (if_eq_if hiff).symm


theorem e43_runsW52_any {L n u : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hbin : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr)
    (h2 : L ≤ 17 → memVal st 2 = 2 * 56 ^ (L - 1))
    (hCb1 : 1 < cbW) (hG6 : 6 ≤ gBaseW n L u) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (e43CodeW n L) st t K ∧ K ≤ 800008 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  have hrun0 := testL17_runs st
  have hmem0 : (execBlock testL17 st).mem = st.mem :=
    AssemblyP1.Noisy5BLGuardRAM2.mem_execBlock_of_all testL17 st (by decide)
  have hN0 : regVal (execBlock testL17 st) 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 0 (by decide)).trans
      hbin.hN
  have hL0r : regVal (execBlock testL17 st) 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 1 (by decide)).trans
      hbin.hL
  have hbin0 : GuardIn20W (execBlock testL17 st) L n u (2 * 56 ^ (L - 1))
      (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr :=
    GuardIn20W.of_mem_eq hbin hmem0 hN0 hL0r
  have hval := testL17_val st
  by_cases h17 : L ≤ 17
  · have h2' : memVal (execBlock testL17 st) 2 = 2 * 56 ^ (L - 1) := by
      unfold memVal
      rw [hmem0]
      exact h2 h17
    have hsup0 : SupIn (execBlock testL17 st) L n u (2 * 56 ^ (L - 1))
        (rbW n L u) (gbW n L u) g rr :=
      supIn_at hLa hbin0 h2'
    have hone : regVal (execBlock testL17 st) rLt = 1 := by
      rw [hval, ite_eq_left (by rw [hbin.hL]; omega)]
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      smallCode_runsW_any hLa hn hL0 hL2 hu3 h17 hgate hgateS (execBlock testL17 st) g rr
        rfl hbin0 hsup0 hCb1 hG6 hUw
    have hone' : ((execBlock testL17 st).get rLt).val = 1 := hone
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.yes (by rw [hone']; norm_num) hrun1),
      ?_, hout1⟩
    have hA : 1 ≤ n * L + 1 := by omega
    omega
  · have h18 : 18 ≤ L := by omega
    have hzero : regVal (execBlock testL17 st) rLt = 0 := by
      rw [hval, ite_eq_right (by rw [hbin.hL]; omega)]
    have hzero' : ((execBlock testL17 st).get rLt).val = 0 := hzero
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      bigCode_runsW52_any hLa hn hL0 hL2 hu3 hgate (execBlock testL17 st) g rr hbin0 h18
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.no hzero' hrun1), ?_, hout1⟩
    have hA : 1 ≤ n * L + 1 := by omega
    omega


theorem e43_global_runsW52_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hgate : gate L u n = true) (h18 : 18 ≤ L)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W1 st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) :
    ∃ t K, Runs (globalCode n L) st t K ∧ K ≤ 803542 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hLa := layoutW_facts hF hL2
  have hnL : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  have hd : DataDisj n L u cbW (gBaseW n L u) (qBaseW n L) (rbW n L u) (gbW n L u) :=
    dataDisj_layout hLa hnL
  have hCbNL := hd.hCbNL
  have hAccG := hd.hAccGBase
  have hScratchG := hd.hScratchGBase
  have hGBaseRb := hd.hGBaseRb
  have hGBaseGb := hd.hGBaseGb
  have hCbGBase := hd.cbGBase
  have hCbQBase := hd.cbQBase
  have hQBaseG := hd.hQBaseGBase
  have hCb5 := hd.hCb5
  have hcb17 : cbW = 17 := rfl
  have hq16 : qBaseW n L = n * L + 16 := rfl
  have hgBase : gBaseW n L u = n * L + 16 + 9 * GQ u := rfl
  have hSBfar : ∀ k, k < 32 →
      ¬(gBaseW n L u ≤ SBw n L + k ∧ SBw n L + k < gBaseW n L u + L) ∧
      ¬(cbW ≤ SBw n L + k ∧ SBw n L + k < cbW + 4) ∧
      ¬(n * L + 4 ≤ SBw n L + k ∧ SBw n L + k < n * L + 12) :=
    fun k hk => not_regions_SBw hLa hk
  have hLowfar : ∀ k, k < cbW →
      ¬(gBaseW n L u ≤ k ∧ k < gBaseW n L u + L) ∧
      ¬(cbW ≤ k ∧ k < cbW + 4) ∧
      ¬(n * L + 4 ≤ k ∧ k < n * L + 12) :=
    fun k hk => not_regions_low hnL hk
  -- (1) `B2` in cell 2
  obtain ⟨s1, hb2, h0b2, h1b2, hfrb2⟩ :=
    b2Code_runs_any st L (by omega) (lt_pow_width (by norm_num)) h.hL
  have h1 : GuardIn20W1 s1 L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr :=
    of_mem_eq_at_two1 hLa h hfrb2 (by rw [h0b2, h.hN]) (by rw [h1b2, h.hL])
  -- (2) the letter pass
  obtain ⟨s2, hLet, hAcc2, hCnt2, hN2, hL2r, hFrame2⟩ :=
    letterAcc_reduced_runs1 hLa (uWordFits_of_gate hgate hL2 hu3) hnL h1
  -- (3) the `(Q)` table
  have hReads2 : ReadsFlat s2 (rbW n L u) rr := by
    intro i j
    have hx : rbW n L u + i.val * L + j.val < 2 ^ width n L := by
      have hlt : i.val * L + j.val < n * L := by
        calc i.val * L + j.val < i.val * L + L := by omega
          _ = (i.val + 1) * L := by ring
          _ ≤ n * L := Nat.mul_le_mul_right _ (by omega)
      have := h1.hRbW
      omega
    have hacc : ¬(n * L + 4 ≤ rbW n L u + i.val * L + j.val ∧
        rbW n L u + i.val * L + j.val < n * L + 12) := by
      have := hGBaseRb
      have := hAccG
      omega
    calc s2.mem (encode (width n L) (rbW n L u + i.val * L + j.val))
        = s1.mem (encode (width n L) (rbW n L u + i.val * L + j.val)) :=
          mem_eq_of_memVal_eq (hFrame2 _ hx (by omega) (by omega) hacc)
      _ = encode (width n L) (rr i j).val := h1.hReads i j
  have hSB0_2 : memVal s2 (SBw n L + 0) = cbW :=
    (hFrame2 _ (SBw_add_lt_width n L 0 (by norm_num)) (hSBfar 0 (by norm_num)).1 (hSBfar 0 (by norm_num)).2.1 (hSBfar 0 (by norm_num)).2.2).trans
      h1.hCb
  have hSB2_2 : memVal s2 (SBw n L + 2) = qBaseW n L :=
    (hFrame2 _ (SBw_add_lt_width n L 2 (by norm_num)) (hSBfar 2 (by norm_num)).1 (hSBfar 2 (by norm_num)).2.1 (hSBfar 2 (by norm_num)).2.2).trans
      h1.hQBase
  have hSB5_2 : memVal s2 (SBw n L + 5) = u + 2 :=
    (hFrame2 _ (SBw_add_lt_width n L 5 (by norm_num)) (hSBfar 5 (by norm_num)).1 (hSBfar 5 (by norm_num)).2.1 (hSBfar 5 (by norm_num)).2.2).trans
      h1.hU2
  have hRb2 : memVal s2 cellRb = rbW n L u :=
    (hFrame2 _ (lt_pow_width (by norm_num)) (hLowfar 3 (by decide)).1 (hLowfar 3 (by decide)).2.1 (hLowfar 3 (by decide)).2.2).trans h1.hMemRb
  obtain ⟨s3, hTabRuns, hQTab3, hG3, hGr3, hReads3, hCnt3, hL3, hN3, hFrame3⟩ :=
    qTabCode_memEqExcept hF hLa hL2 s2 rr hReads2 hSB2_2 hRb2 hSB5_2 hSB0_2 hL2r hN2
  -- (4) the genome copy and the count table
  have hSB0_3 : memVal s3 (SBw n L + 0) = cbW :=
    (hFrame3 _ (SBw_add_lt_width n L 0 (by norm_num)) (by
      rintro (hp | hp)
      · exact not_qtab_of_ge_end (n := n) (L := L) (u := u) (x := SBw n L + 0) (le_trans hLa.hq_SB (Nat.le_add_right _ _)) hp
      · exact not_cb_region_of_ge (by have := hCbGBase; have := hScratchG; omega) hp)).trans
      hSB0_2
  have hSB1_2 : memVal s2 (SBw n L + 1) = gBaseW n L u :=
    (hFrame2 _ (SBw_add_lt_width n L 1 (by norm_num)) (hSBfar 1 (by norm_num)).1
      (hSBfar 1 (by norm_num)).2.1 (hSBfar 1 (by norm_num)).2.2).trans h1.hGBase
  have hSB1_3 : memVal s3 (SBw n L + 1) = gBaseW n L u :=
    (hFrame3 _ (SBw_add_lt_width n L 1 (by norm_num)) (by
      rintro (hp | hp)
      · exact not_qtab_of_ge_end (n := n) (L := L) (u := u) (x := SBw n L + 1) (le_trans hLa.hq_SB (Nat.le_add_right _ _)) hp
      · exact not_cb_region_of_ge (by have := hCbGBase; have := hScratchG; omega) hp)).trans
      hSB1_2
  have hGb2 : memVal s2 cellGb = gbW n L u :=
    (hFrame2 _ (lt_pow_width (by norm_num)) (hLowfar 4 (by decide)).1 (hLowfar 4 (by decide)).2.1 (hLowfar 4 (by decide)).2.2).trans h1.hMemGb
  have hGb3 : memVal s3 cellGb = gbW n L u :=
    (hFrame3 _ (lt_pow_width (by norm_num)) (by
      rintro (hp | hp)
      · exact not_qtab_low hnL (by decide) hp
      · exact (hLowfar 4 (by decide)).2.1 hp)).trans hGb2
  have hGen2 : GenomeFlat s2 (gbW n L u) g := by
    intro j
    have hx : gbW n L u + j.val < 2 ^ width n L := by have := h1.hGbW; omega
    have hacc : ¬(n * L + 4 ≤ gbW n L u + j.val ∧ gbW n L u + j.val < n * L + 12) :=
      not_acc_of_ge (n := n) (L := L) (u := u) (x := gbW n L u + j.val) (by have := hGBaseGb; omega)
    calc s2.mem (encode (width n L) (gbW n L u + j.val))
        = s1.mem (encode (width n L) (gbW n L u + j.val)) :=
          mem_eq_of_memVal_eq (hFrame2 _ hx (not_gbase_region_of_ge (by have := hGBaseGb; omega)) (not_cb_region_of_ge (by have := hd.cbGb; omega)) hacc)
      _ = encode (width n L) (g j).val := h1.hGenome j
  have hGen3 : GenomeFlat s3 (gbW n L u) g := by
    intro j
    have hx : gbW n L u + j.val < 2 ^ width n L := by have := h1.hGbW; omega
    have hP : ¬((qBaseW n L ≤ gbW n L u + j.val ∧
          gbW n L u + j.val < qBaseW n L + 9 * GQ u) ∨
        (cbW ≤ gbW n L u + j.val ∧ gbW n L u + j.val < cbW + 4)) := by
      rintro (hp | hp)
      · have := hQBaseG
        omega
      · have := hd.cbGb
        omega
    calc s3.mem (encode (width n L) (gbW n L u + j.val))
        = s2.mem (encode (width n L) (gbW n L u + j.val)) :=
          mem_eq_of_memVal_eq (hFrame3 _ hx hP)
      _ = encode (width n L) (g j).val := hGen2 j
  have hAcc3 : AccMem s3 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) := by
    constructor
    · intro a
      have ha : a.val < 4 := a.isLt
      have hx : n * L + 4 + a.val < 2 ^ width n L := by have := hLa.hAccW; omega
      have hP : ¬((qBaseW n L ≤ n * L + 4 + a.val ∧
            n * L + 4 + a.val < qBaseW n L + 9 * GQ u) ∨
          (cbW ≤ n * L + 4 + a.val ∧ n * L + 4 + a.val < cbW + 4)) := by
        rintro (hp | hp)
        · unfold qBaseW at hp
          omega
        · unfold cbW at hp
          omega
      calc s3.mem (encode (width n L) (n * L + 4 + a.val))
          = s2.mem (encode (width n L) (n * L + 4 + a.val)) :=
            mem_eq_of_memVal_eq (hFrame3 _ hx hP)
        _ = encode (width n L) (letterSum rr a) := hAcc2.1 a
    · intro a
      have ha : a.val < 4 := a.isLt
      have hx : n * L + 8 + a.val < 2 ^ width n L := by have := hLa.hAccW; omega
      have hP : ¬((qBaseW n L ≤ n * L + 8 + a.val ∧
            n * L + 8 + a.val < qBaseW n L + 9 * GQ u) ∨
          (cbW ≤ n * L + 8 + a.val ∧ n * L + 8 + a.val < cbW + 4)) := by
        rintro (hp | hp)
        · unfold qBaseW at hp
          omega
        · unfold cbW at hp
          omega
      calc s3.mem (encode (width n L) (n * L + 8 + a.val))
          = s2.mem (encode (width n L) (n * L + 8 + a.val)) :=
            mem_eq_of_memVal_eq (hFrame3 _ hx hP)
        _ = encode (width n L) (letterSqSum rr a) := hAcc2.2 a
  have hL3' : regVal s3 rL = L := hL3.trans hL2r
  have hGenLt : gbW n L u + L < 2 ^ width n L := by have := hLa.hRbW; unfold gbW; omega
  obtain ⟨s4, K4, hPc, hK4, hGMem4, hCnt4, _hGen4, hAcc4, hFrame4⟩ :=
    preCodeW_runs (u := u) (_rb := rbW n L u) (gb := gbW n L u) (cb := cbW)
      (gBase := gBaseW n L u) (_qbase := qBaseW n L) (_bndBase := bndBaseW n L u)
      hLa (by omega) hnL hCbNL hCbGBase hGBaseGb hGenLt hAccG s3 hL3' hSB0_3 hSB1_3 hGb3
      hGen3 hAcc3
  -- (5) the full bundle at the end of the preprocessing
  have hQTab4 : AssemblyP1.Noisy5BLGuardRAM6.QTabMem s4 (qBaseW n L) n L u rr :=
    qTabMem_frame hFrame4 hQBaseG hCbQBase h1.hQw hQTab3
  have hN4 : regVal s4 0 = n := by
    have h := (regVal_zero_one_of_runs hPc).1
    exact h.trans (hN3.trans hN2)
  have hL4 : regVal s4 1 = L := by
    have h := (regVal_zero_one_of_runs hPc).2
    exact h.trans (hL3.trans hL2r)
  have hCompFrame : ∀ x, x < 2 ^ width n L → ¬(gBaseW n L u ≤ x ∧ x < gBaseW n L u + L) →
      ¬(cbW ≤ x ∧ x < cbW + 4) → ¬(n * L + 4 ≤ x ∧ x < n * L + 12) →
      ¬(qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) → memVal s4 x = memVal s1 x := by
    intro x hx hg hcb hacc htab
    have hP : ¬((qBaseW n L ≤ x ∧ x < qBaseW n L + 9 * GQ u) ∨
        (cbW ≤ x ∧ x < cbW + 4)) := by
      rintro (hp | hp)
      · exact htab hp
      · exact hcb hp
    have h34 : memVal s4 x = memVal s3 x := hFrame4 x hx hg hcb
    have h23 : memVal s3 x = memVal s2 x := hFrame3 x hx hP
    have h12 : memVal s2 x = memVal s1 x := hFrame2 x hx hg hcb hacc
    rw [h34, h23, h12]
  have hFull : GuardIn20W s4 L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr :=
    guardIn20W_frame_of1 hLa hnL h1 hd hCompFrame hGMem4 hCnt4 hAcc4 hQTab4 hN4 hL4
  -- (7) the preprocessing run
  rw [hK4] at hPc
  have hpre : Runs (preCode n L) st s4
      (32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217) := by
    have h0 := Runs.seq (Runs.seq hb2 hLet) (Runs.seq hTabRuns hPc)
    have hc : 1 + (1 + (6 * L + 11) + (16 * (n * L) + 136 * n + 105)) +
        (1 + ((16 * L + 136) * n + 96 * GQ u + 55) + (30 * L + 43)) =
        32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217 := by ring
    exact hc ▸ h0
  -- (8) the guard
  have hgateS : gateSmall L (u + 34) n = true := gateSmall_at_u34_of_gate hgate hL2
  have hUw : u + 34 < 2 ^ width n L := by
    have h34 : 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n L :=
      le_trans (by norm_num) hF.h235
    have h1 : u + 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n L +
        AssemblyP1.Noisy5BLGuardCost.Pw n L := Nat.add_le_add hF.huP h34
    exact lt_of_le_of_lt (le_trans h1 hLa.hPP) hLa.hPw2W
  have hCb1 : 1 < cbW := by unfold cbW; norm_num
  have hG6 : 6 ≤ gBaseW n L u := by unfold gBaseW; omega
  obtain ⟨t, Kg, hguard, hKg, hout⟩ :=
    e43_runsW52_any hLa hF.hn0 (by omega) hL2 hu3 hgate hgateS s4 g rr hFull
      (fun h17 => absurd h17 (by omega)) hCb1 hG6 hUw
  refine ⟨t, 1 + (32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217) + Kg,
    Runs.seq hpre hguard, ?_, hout⟩
  -- (9) the constant
  have hu : u ≤ n := hF.huN
  have hGQ : GQ u ≤ 6 * n + 25 := by unfold GQ; omega
  have hGQ96 : 96 * GQ u ≤ 576 * n + 2400 := by
    have := Nat.mul_le_mul_left 96 hGQ
    omega
  have hn0 : 0 < n := hF.hn0
  have hL0 : 0 < L := by omega
  have hnL1 : 1 ≤ n * L := Nat.mul_pos hn0 hL0
  have hLx : L ≤ n * L := by
    calc L = 1 * L := (one_mul L).symm
      _ ≤ n * L := Nat.mul_le_mul_right L hn0
  have hnx : n ≤ n * L := by
    calc n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * L := Nat.mul_le_mul_left n (by omega)
  have hKpre : 32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217 ≤ 3533 * (n * L + 1) :=
    pre_cost_bound hn0 hL0 hF.huN
  have hKg' : Kg ≤ 800008 * (n * L + 1) := hKg
  have hfin : 1 + (32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217) + Kg
      ≤ 803542 * (n * L + 1) := by
    have hstep : 1 + (32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217) + Kg
        ≤ 1 + 3533 * (n * L + 1) + 800008 * (n * L + 1) :=
      Nat.add_le_add (Nat.add_le_add_left hKpre 1) hKg'
    have hx1 : 1 ≤ n * L + 1 := by omega
    have hcalc : 1 + 3533 * (n * L + 1) + 800008 * (n * L + 1)
        ≤ 803542 * (n * L + 1) := by
      calc 1 + 3533 * (n * L + 1) + 800008 * (n * L + 1)
          = 1 + 803541 * (n * L + 1) := by ring
        _ ≤ (n * L + 1) + 803541 * (n * L + 1) := Nat.add_le_add_right hx1 _
        _ = 803542 * (n * L + 1) := by ring
    exact le_trans hstep hcalc
  exact hfin

/-- **The whole guard with setup, for `18 <= L`, with no word-fit
hypothesis.**  Same constant `803843` as the q55 branches, but valid for
every `L >= 18` instead of only `L <= 97` (width) or `L <= 135` (gate). -/

theorem e43_global_runsW52_of_setup_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (h18 : 18 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hpre : GuardIn20Pre50 st L n u g rr) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hnL : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  have hLn : L ≤ n * L := Nat.le_mul_of_pos_left L hF.hn0
  obtain ⟨t1, hsetup, hG⟩ := setup_runs50 hF hL2 hpre
  obtain ⟨t2, K2, hglob, hK2, hout⟩ := e43_global_runsW52_any hF hL2 hu3 hgate h18 hG
  refine ⟨t2, _, Runs.seq hsetup hglob, ?_, hout⟩
  have hlog : Nat.log 2 (n * L + L + 2) ≤ 4 * (n * L + 1) := by
    have h1 : Nat.log 2 (n * L + L + 2) ≤ n * L + L + 2 := Nat.log_le_self _ _
    omega
  have hclog : ceilLog2 (16 * L) ≤ 16 * (n * L + 1) := by
    have h1 : ceilLog2 (16 * L) ≤ 16 * L := Nat.clog_le_of_le_pow (le_two_pow (16 * L))
    omega
  have hK1 : 1 + (11 * Nat.log 2 (n * L + L + 2) + 36) +
      (1 + 5 + (1 + (10 * ceilLog2 (16 * L) + 31) + (2 * (flat specs48).length + 1))) ≤
      300 * (n * L + 1) := by
    rw [flat_specs48_length]
    omega
  omega

/-- **E43 unconditionally, for every `L`.**  Below `L = 98` this is the q55
width branch (`e43_global_runsW_small97`); from `L = 98` on it is the
no-word-fit branch `e43_global_runsW52_of_setup`.  No `B2Fits`, no
multi-word arithmetic, same constant `803843`. -/

theorem e43_global_runsW_all_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hpre : GuardIn20Pre50 st L n u g rr) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  by_cases h97 : L ≤ 97
  · exact e43_global_runsW_small97_any hF hL2 h97 hu3 hgate hpre
  · exact e43_global_runsW52_of_setup_any hF hL2 (by omega) hu3 hgate hpre


end AssemblyP1.Noisy5BLGuardVUMChain52
