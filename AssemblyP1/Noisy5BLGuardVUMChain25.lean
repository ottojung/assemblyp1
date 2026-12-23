import AssemblyP1.Noisy5BLGuardRAM25
import AssemblyP1.Noisy5BLGuardVUMChain21
import AssemblyP1.Noisy5BLGuardVUMChain24

/-!
# Re-threading `3 <= u`: `RAM25`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

* `bndGuard_runsHigh_any`: `bndGuard_runsHigh` at `3 <= u`; its only use of
  `6 <= u` was the `tail_runs` call, now `tail_runs_any`
  (`AssemblyP1/Noisy5BLGuardVUMChain21.lean`).  The rest of the proof
  (`bndSetup20_specHigh`, `bndStage_runs_frame`, `GuardIn.of_frameHigh`,
  the `cost_arith` bound) is unchanged.
* `lGuard_runsWHigh_any`: `lGuard_runsWHigh` at `3 <= u`; it uses `3 <= u`
  only at the `sBranch_runsW` call (now `sBranch_runsW_any`,
  `AssemblyP1/Noisy5BLGuardVUMChain24.lean`) and at the `bndGuard_runsHigh`
  call (now `bndGuard_runsHigh_any`).  Both branches (`L <= 17` through the
  `(S)` test, `18 <= L` through the `(BND)` guard) are unchanged.

Same statements, costs (`7000 * (n * L + 1)`, `400000 * (n * L + 1)`) and
output bits as the originals in `Noisy5BLGuardRAM25`.  The originals and the
chain above `Noisy5BLGuardRAM25` still declare `6 <= u`; E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardVUMChain25

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (encode_inj encode_ne ReadsFlat CntMem AccMem
  regVal_of_preserves mem_put)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_lt_val
  regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all VumFits
  vumFits_of_gate lePw_of_pow)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ mov_val)
open AssemblyP1.Noisy5BLGuardRAM7 (GB)
open AssemblyP1.Noisy5BLGuardRAM8 (rBi)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM10 (bndStage_cost_le wOK)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn memVal memVal_def memVal_store_same
  memVal_store_other load_memVal lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM19 (SB SB_add_lt_width ldList ldList_length ldList_spec
  cellN cellRb cellGb outOK GuardIn)
open AssemblyP1.Noisy5BLGuardRAM20 (GuardIn20 bndSetup20 bndSetup20_length bndSetup20_split
  bndSetup20_reg bndLd bndVals BndRegs memVal_frame mem_frame bndStage_runs_frame
  guardLd_spec guardLd guardLd_length)
open AssemblyP1.Noisy5BLGuardRAM21 (bndGuardCode bndGuard_runs allOK midOK tail_runs
  cost_arith)
open AssemblyP1.Noisy5BLGuardRAM22 (sBranchCode bumpU bumpU_runs bumpU_spec
  mem_eq_of_memVal_eq lGuardCode testL17 testL17_runs testL17_val rLt SupIn.of_mem_eq
  GuardIn20.of_mem_eq)
open AssemblyP1.Noisy5BLGuardCost (GateFacts Pw pw_pow_lt_width add_le_pw_succ
  two_mul_pw_le const_le_pw le_pw_of_le two_le_pw letterSum_le)
open AssemblyP1.Noisy5BLGuardQ7 (SconjSmall gateSmall gateSmall_eq_true_iff)
open AssemblyP1.Noisy5BLGuardPsi (gate gate_eq_true_iff ceilLog2)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum psiOK smallConjOK
  smallConjOK_iff primOK uOK vConjOK bndConjOK qConjOK umConjOK)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.ResearchQuestions (DNARead DNA)
open AssemblyP1.Noisy5BLGuardRAM25
open AssemblyP1.Noisy5BLGuardVUMChain21 (tail_runs_any)
open AssemblyP1.Noisy5BLGuardVUMChain24 (sBranch_runsW_any)

theorem bndGuard_runsHigh_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u) (hgate : gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20High st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    ∃ t K, Runs bndGuardCode st t K ∧ K ≤ 7000 * (n * L + 1) ∧
      regVal t outOK = (if allOK L n u hn hL0 g rr then 1 else 0) := by
  obtain ⟨hreg, hmem⟩ := bndSetup20_specHigh st g rr hbin
  have hR0 : Runs (block bndSetup20) st (execBlock bndSetup20 st) 63 := by
    have h := block_runs bndSetup20 st
    rwa [show 2 * bndSetup20.length + 1 = 63 by rw [bndSetup20_length]] at h
  obtain ⟨t1, K1, hR1, hK1, hiff, hfr⟩ :=
    bndStage_runs_frame hgate hL2 (by omega) hn hL0 g rr (execBlock bndSetup20 st)
      hreg.hN hreg.hLr hreg.hOne hreg.hZero hreg.hC0 hreg.hL59 hreg.hBase hreg.hRb
      hreg.hGb hreg.hAi hreg.hBi hreg.hTwo hreg.hS0 hreg.hOut0 hreg.hRem0
      hbin.hRbW hbin.hGbW hbin.hBndW hbin.hBndDisjR hbin.hDisjG hbin.hReads hbin.hGenome
  have hLn : L ≤ n := by
    have h := (gate_eq_true_iff L u n).mp hgate
    have h1 : L ≤ 10 ^ 7 * L := Nat.le_mul_of_pos_left L (by norm_num)
    have hpos : 0 < u + ceilLog2 L + 3 := by positivity
    have h2 : 10 ^ 7 * L ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) :=
      Nat.le_mul_of_pos_right (10 ^ 7 * L) hpos
    exact le_trans h1 (le_trans h2 h)
  have hK1le : K1 ≤ 2944 * n * L + 25 := by
    rw [hK1]
    exact bndStage_cost_le hL2 hLn
  have hbase0 : memVal (execBlock bndSetup20 st) cellN = memVal st cellN := by
    unfold memVal; rw [hmem]
  have hbaseL : memVal (execBlock bndSetup20 st) (SB + 16) = memVal st (SB + 16) := by
    unfold memVal; rw [hmem]
  have hmem0 : memVal t1 cellN = n :=
    (memVal_frame (a := cellN) hfr (lt_pow_width (by norm_num))
      (Or.inl (by have h := hbin.hLow; simp only [cellN]; omega))).trans (hbase0.trans hbin.hMem0)
  have hmemL : memVal t1 (SB + 16) = L :=
    (memVal_frame (a := SB + 16) hfr (SB_add_lt_width n L 16 (by norm_num))
      (Or.inl (by have := hbin.hSB; omega))).trans (hbaseL.trans hbin.hMemL)
  have hR2' : Runs (block (ldList guardLd)) t1 (execBlock (ldList guardLd) t1) 9 := by
    have h := block_runs (ldList guardLd) t1
    rw [show 2 * (ldList guardLd).length + 1 = 9 by rw [ldList_length, guardLd_length]] at h
    exact h
  obtain ⟨hN2, hL2', _hmem2⟩ := guardLd_spec t1 hmem0 hmemL
  have hwOK2 : regVal (execBlock (ldList guardLd) t1) wOK = regVal t1 wOK := by
    show ((execBlock (ldList guardLd) t1).get wOK).val = (t1.get wOK).val
    rw [run_frame hR2' (preserves_block wOK (ldList guardLd) (by decide))]
  have hgin : GuardIn (execBlock (ldList guardLd) t1) L n u B2 rb gb cb gBase qbase g rr :=
    GuardIn.of_frameHigh hin hfr hbin.hLow hbin.hSB hbin.hBndDisjR hbin.hDisjG hbin.hRbW
      hbin.hGbW hin.hGw hbin.hCbOut hbin.hAcc4Out hbin.hAcc8Out hbin.hAccW hbin.hQOut
      hin.hQw hbin.hGBaseOut hN2 hL2'
  obtain ⟨t2, K2, hR2, hK2, hout2⟩ :=
    tail_runs_any hn hL0 hL2 hu (execBlock (ldList guardLd) t1) g rr hgin
      (bndConjOK hn hL0 u g rr) rfl (by rw [hwOK2]; exact hiff)
  refine ⟨t2, _, Runs.seq hR0 (Runs.seq hR1 (Runs.seq hR2' hR2)), ?_, ?_⟩
  · exact cost_arith K1 K2 (n * L) (by rwa [show 2944 * (n * L) = 2944 * n * L by ring]) hK2
  · rw [hout2]
    rfl

theorem lGuard_runsWHigh_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u)
    (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr)
    (hbin : GuardIn20High st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs lGuardCode st t K ∧ K ≤ 400000 * (n * L + 1) ∧
      regVal t outOK = (if L ≤ 17 then
          (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)
        else (if allOK L n u hn hL0 g rr then 1 else 0)) := by
  have hrun0 := testL17_runs st
  have hmem0 : (execBlock testL17 st).mem = st.mem :=
    mem_execBlock_of_all testL17 st (by decide)
  have hN0 : regVal (execBlock testL17 st) 0 = n :=
    (regVal_execBlock_of_preserves testL17 st 0 (by decide)).trans hbin.hN
  have hL0r : regVal (execBlock testL17 st) 1 = L :=
    (regVal_execBlock_of_preserves testL17 st 1 (by decide)).trans hbin.hL
  have hbin0 : GuardIn20High (execBlock testL17 st) L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20High.of_mem_eq hbin hmem0 hN0 hL0r
  have hsup0 : SupIn (execBlock testL17 st) L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem0
      (regVal_execBlock_of_preserves testL17 st 1 (by decide))
  have hCb0 : memVal (execBlock testL17 st) (SB + 0) = cb := by
    rw [memVal_def, hmem0]; exact hbin.hCb
  have hCnt0 : CntMem (execBlock testL17 st) cb (fun a => readCount g a) := by
    intro a
    rw [hmem0]
    exact hbin.hCnt a
  have hAcc0 : AccMem (execBlock testL17 st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hbin.hAcc
    constructor
    · intro a; rw [hmem0]; exact hA1 a
    · intro a; rw [hmem0]; exact hA2 a
  have hval := testL17_val st
  by_cases h17 : L ≤ 17
  · have hone : regVal (execBlock testL17 st) rLt = 1 := by
      rw [hval, ite_eq_left (by rw [hbin.hL]; omega)]
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      sBranch_runsW_any hn hL0 hL2 hu h17 hgateS (execBlock testL17 st) g rr hB2def
        hbin.hGbW hbin.hRbW hsup0 hN0 hCb0 hbin.hCb4 hCb1 hCnt0 hAcc0 hbin.hAccW hUw
    have hone' : ((execBlock testL17 st).get rLt).val = 1 := hone
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.yes (by rw [hone']; norm_num) hrun1),
      ?_, ?_⟩
    · omega
    · rw [hout1, ite_eq_left h17]
  · have hlt : ¬ regVal st 1 < 18 := by rw [hbin.hL]; omega
    have hzero : regVal (execBlock testL17 st) rLt = 0 := by rw [hval, ite_eq_right hlt]
    have hzero' : ((execBlock testL17 st).get rLt).val = 0 := hzero
    obtain ⟨t, K, hrun1, hK1, hout1⟩ :=
      bndGuard_runsHigh_any hn hL0 hL2 hu hgate (execBlock testL17 st) g rr
        (GuardIn.of_mem_eq hin hmem0 hN0 hL0r) hbin0
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.no hzero' hrun1), ?_, ?_⟩
    · omega
    · rw [hout1, ite_eq_right h17]

end AssemblyP1.Noisy5BLGuardVUMChain25
