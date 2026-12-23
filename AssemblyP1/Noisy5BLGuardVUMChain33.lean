import AssemblyP1.Noisy5BLGuardRAM33
import AssemblyP1.Noisy5BLGuardVUMChain18
import AssemblyP1.Noisy5BLGuardCapstone

/-!
# Re-threading `3 <= u`: the width-dependent chain of `RAM33`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

The q64 packet, continuation: the `SBw n L` port of the guard links.

* `afterQ_runsW_any`: `afterQ_runsW_any` at `3 <= u`; the binder was inert (the
  proof never used it), so the proof is unchanged.
* `guardMid_runsW_any`, `tail_runsW_any`, `bndGuard_runsW_any`: the same
  chain at `3 <= u`, each consuming the previous `_any` link; the `(BND)`
  frame `bndStage_runs_frame` already took `3 <= u`.
* `sBranch_runsW_any`: `sBranch_runsW_any` at `3 <= u`; consumes
  `sConj_runsW_any` (`AssemblyP1/Noisy5BLGuardVUMChain18.lean`) and
  `vumFits_at_u34_of_gateSmall_any`
  (`AssemblyP1/Noisy5BLGuardCapstone.lean`), the two sites that needed
  `6 <= u`.
* `lGuard_runsW_any`, `bigCode_runsW_any`: the same at `3 <= u`, consuming
  the `_any` links above; `bigCode_runsW_any` keeps `hu3 : 3 <= u` for
  `uWordFits_of_gate`/`uStatFits_of_gate`.

Same statements, costs and output bits as the originals in
`Noisy5BLGuardRAM33`.  The originals still declare `6 <= u`; E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardVUMChain33

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM (CntMem AccMem ReadsFlat regVal_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM6 (memSafeCode_block QTabMem Runs.mem_eq)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM16 (memVal_congr)
open AssemblyP1.Noisy5BLGuardRAM19 (ldList ldList_length ldList_spec ldList_preserves
  gateSetup gateSetupCode gateSetup_length gateSetup_spec qVals vumVals primVals
  cellN cellU cellRb cellGb outOK
  gateCode_preserves gateCode_memSafe qCode6_preserves qCode6_memSafe
  vumCode_preserves_one vumCode_memSafe failCode succCode fail_runs fail_val succ_runs succ_val
  bPrim bUM bV bQ bGate)
open AssemblyP1.Noisy5BLGuardRAM20 (bndEqTest bndEqTest_length bndEqTest_runs bndEqTest_val
  memVal_frame mem_frame BndRegs bndStage_runs_frame)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardInW GuardIn20W LayoutW)
open AssemblyP1.Noisy5BLGuardRAM32 (SBw_add_lt_width)
open AssemblyP1.Noisy5BLGuardRAM8 (rBi)
open AssemblyP1.Noisy5BLGuardRAM18 (bit_eq_zero_of_eq_false bit_eq_one_of_eq_true)
open AssemblyP1.Noisy5BLGuardVUMChain18 (sConj_runsW_any)
open AssemblyP1.Noisy5BLGuardCapstone (vumFits_at_u34_of_gateSmall_any)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum primOK vConjOK umConjOK
  qConjOK bndConjOK)
open AssemblyP1.Noisy5BLGuardPsi (GQ gate gate_eq_true_iff ceilLog2)
open AssemblyP1.ResearchQuestions (DNARead)
open AssemblyP1.Noisy5BLGuardRAM33
open AssemblyP1.Noisy5BLGuardRAM (uCode uCode_runs uWordFits_of_gate uStatFits_of_gate
  uOK_value rN rL rOne rSumBase rSqBase)

theorem afterQ_runsW_any {L n u : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L)
    (hL2 : 2 ≤ L) (hu : 3 ≤ u)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb gBase qbase : ℕ)
    (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true)
    (hN : regVal st 0 = n) (hLr : regVal st 1 = L) (hU : regVal st 2 = u)
    (hQBase : memVal st (SBw n L + 2) = qbase)
    (hQw : qbase + 9 * AssemblyP1.Noisy5BLGuardPsi.GQ u < 2 ^ width n L)
    (hQTab : QTabMem st qbase n L u rr)
    (hU2 : memVal st (SBw n L + 5) = u + 2) (hOne : memVal st (SBw n L + 7) = 1)
    (hNL4 : memVal st (SBw n L + 3) = n * L + 4)
    (hNL8 : memVal st (SBw n L + 4) = n * L + 8)
    (hCb : memVal st (SBw n L + 0) = cb) (hcb4 : cb + 4 ≤ 2 ^ width n L)
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hGBase : memVal st (SBw n L + 1) = gBase) (hGw : gBase + 2 * L < 2 ^ width n L)
    (hGmem : GMem st gBase g) :
    ∃ t K, Runs (afterQW n L) st t K ∧ K ≤ 3400 * (n * L) + 4000 ∧
      regVal t outOK = (if (qConjOK hn u rr && vConjOK hn (u + 2) g rr &&
        umConjOK hn hL0 u g rr && primOK g) then 1 else 0) := by
  obtain ⟨hBase, hmem⟩ := qSetupW_spec hLa st hQBase
  have hrunQS : Runs (block (ldList (qSetupW n L))) st
      (execBlock (ldList (qSetupW n L)) st) 5 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (ldList (qSetupW n L)) st
    rw [show 2 * (ldList (qSetupW n L)).length + 1 = 5 by
      rw [ldList_length, qSetupW_length]] at h
    exact h
  have hN1 : regVal (execBlock (ldList (qSetupW n L)) st) 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunQS
      (ldList_preserves (qSetupW n L) (r := 0) (by decide)
        (by simp [qSetupW]))).trans hN
  have hL1 : regVal (execBlock (ldList (qSetupW n L)) st) 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunQS
      (ldList_preserves (qSetupW n L) (r := 1) (by decide)
        (by simp [qSetupW]))).trans hLr
  have hU1 : regVal (execBlock (ldList (qSetupW n L)) st) 2 = u :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunQS
      (ldList_preserves (qSetupW n L) (r := 2) (by decide)
        (by simp [qSetupW]))).trans hU
  have hQTab1 : QTabMem (execBlock (ldList (qSetupW n L)) st) qbase n L u rr := by
    intro j
    unfold QTabMem at hQTab
    rw [hmem]
    exact hQTab j
  obtain ⟨t1, K1, hrun1, hOK1, hK1, hK1le⟩ :=
    AssemblyP1.Noisy5BLGuardRAM6.qCode_runs (execBlock (ldList (qSetupW n L)) st) rr
      hgate hL2 (by omega) hn hN1 hL1 hU1 hBase hQw hQTab1
  have hN1' : regVal t1 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1
      (qCode6_preserves (r := 0) (by decide))).trans hN1
  have hL1' : regVal t1 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1
      (qCode6_preserves (r := 1) (by decide))).trans hL1
  have hmemQ : t1.mem = st.mem :=
    (AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 qCode6_memSafe).trans hmem
  cases hq : qConjOK hn u rr with
  | false =>
    have hQ0 : (t1.get AssemblyP1.Noisy5BLGuardRAM19.qOK).val = 0 :=
      hOK1.trans (AssemblyP1.Noisy5BLGuardRAM18.bit_eq_zero_of_eq_false hq)
    have hrunB : Runs (bQW n L) t1 (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hQ0 (fail_runs t1)
    refine ⟨_, _, Runs.seq hrunQS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [fail_val]
    simp
  | true =>
    have hQ1 : (t1.get AssemblyP1.Noisy5BLGuardRAM19.qOK).val = 1 :=
      hOK1.trans (AssemblyP1.Noisy5BLGuardRAM18.bit_eq_one_of_eq_true hq)
    have hU2' : memVal t1 (SBw n L + 5) = u + 2 := (memVal_congr (a := SBw n L + 5) hmemQ).trans hU2
    have hOne' : memVal t1 (SBw n L + 7) = 1 := (memVal_congr (a := SBw n L + 7) hmemQ).trans hOne
    have hNL4' : memVal t1 (SBw n L + 3) = n * L + 4 :=
      (memVal_congr (a := SBw n L + 3) hmemQ).trans hNL4
    have hNL8' : memVal t1 (SBw n L + 4) = n * L + 8 :=
      (memVal_congr (a := SBw n L + 4) hmemQ).trans hNL8
    have hCb' : memVal t1 (SBw n L + 0) = cb := (memVal_congr (a := SBw n L + 0) hmemQ).trans hCb
    have hGBase' : memVal t1 (SBw n L + 1) = gBase :=
      (memVal_congr (a := SBw n L + 1) hmemQ).trans hGBase
    have hCnt' : CntMem t1 cb (fun a => readCount g a) := by
      intro a
      unfold CntMem at hCnt
      rw [hmemQ]
      exact hCnt a
    have hAcc' : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) := by
      obtain ⟨hA1, hA2⟩ := hAcc
      exact ⟨fun a => by rw [hmemQ]; exact hA1 a, fun a => by rw [hmemQ]; exact hA2 a⟩
    have hGmem' : GMem t1 gBase g := by
      intro j
      rw [hmemQ]
      exact hGmem j
    have hu_nL : u ≤ n * L := by
      have h1 : u ≤ n := by
        have h := (AssemblyP1.Noisy5BLGuardPsi.gate_eq_true_iff L u n).mp hgate
        have hpos : 0 < 10 ^ 7 * L := Nat.mul_pos (by norm_num) (by omega)
        have h2 : u + AssemblyP1.Noisy5BLGuardPsi.ceilLog2 L + 3 ≤
            10 ^ 7 * L * (u + AssemblyP1.Noisy5BLGuardPsi.ceilLog2 L + 3) := by
          calc u + AssemblyP1.Noisy5BLGuardPsi.ceilLog2 L + 3 =
              1 * (u + AssemblyP1.Noisy5BLGuardPsi.ceilLog2 L + 3) := by ring
            _ ≤ 10 ^ 7 * L * (u + AssemblyP1.Noisy5BLGuardPsi.ceilLog2 L + 3) :=
                Nat.mul_le_mul_right _ hpos
        omega
      calc u ≤ n := h1
        _ = n * 1 := by ring
        _ ≤ n * L := Nat.mul_le_mul_left n (by omega)
    obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
      afterVum_runsW hLa hn hL0 hL2 (by omega) t1 g rr cb gBase hgate hN1' hL1' hU2' hOne'
        hNL4' hNL8' hCb' hcb4 hCnt' hAcc' hGBase' hGw hGmem'
    have hrunB : Runs (bQW n L) t1 t2 (1 + K2) :=
      Runs.yes (by rw [hQ1]; norm_num) hrun2
    refine ⟨_, _, Runs.seq hrunQS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [hout2]
    simp

set_option maxHeartbeats 1600000 in
/-- **The assembled guard fragment at `SBw n L`.**  From `GuardInW`, one run
of `guardMidCodeW n L` costs at most `4000 * (nL + 1)` steps and leaves in
`outOK` the conjunction bit of the gate, `(Q)`, `(V)`, `(UM)` and primitivity
stages. -/
theorem guardMid_runsW_any {L n u : ℕ} (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L)
    (hL2 : 2 ≤ L) (hu : 3 ≤ u)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (B2 rb gb cb gBase qbase : ℕ) (hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr) :
    ∃ t K, Runs (guardMidCodeW n L) st t K ∧ K ≤ 4000 * (n * L + 1) ∧
      regVal t outOK = (if (AssemblyP1.Noisy5BLGuardPsi.gate L u n && qConjOK hn u rr &&
        vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr && primOK g) then 1 else 0) := by
  obtain ⟨h2, hmem⟩ := gateSetup_spec st hin.hU
  have hrunGS : Runs (block (ldList gateSetup)) st (execBlock (ldList gateSetup) st) 5 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (ldList gateSetup) st
    rw [show 2 * (ldList gateSetup).length + 1 = 5 by
      rw [ldList_length, gateSetup_length]] at h
    exact h
  have hN1 : regVal (execBlock (ldList gateSetup) st) 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunGS
      (ldList_preserves gateSetup (r := 0) (by decide) (by decide))).trans hin.hN
  have hL1 : regVal (execBlock (ldList gateSetup) st) 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunGS
      (ldList_preserves gateSetup (r := 1) (by decide) (by decide))).trans hin.hL
  obtain ⟨t1, K1, hrun1, hOK1, hK1, hK1le⟩ :=
    AssemblyP1.Noisy5BLGuardRAM4.gateCode_runs (execBlock (ldList gateSetup) st)
      (by omega) hL2 hN1 hL1 h2
  have hmemG : t1.mem = st.mem :=
    (AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 gateCode_memSafe).trans hmem
  have hN2 : regVal t1 0 = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1
      (gateCode_preserves (by decide))).trans hN1
  have hL2r : regVal t1 1 = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1
      (gateCode_preserves (by decide))).trans hL1
  have hU2 : regVal t1 2 = u :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun1
      (gateCode_preserves (by decide))).trans h2
  cases hg : AssemblyP1.Noisy5BLGuardPsi.gate L u n with
  | false =>
    have hG0 : (t1.get AssemblyP1.Noisy5BLGuardRAM19.gOK).val = 0 :=
      hOK1.trans (by rw [hg]; rfl)
    have hrunB : Runs (bGateW n L) t1 (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hG0 (fail_runs t1)
    refine ⟨_, _, Runs.seq hrunGS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [fail_val]
    simp
  | true =>
    have hG1 : (t1.get AssemblyP1.Noisy5BLGuardRAM19.gOK).val = 1 :=
      hOK1.trans (by rw [hg]; rfl)
    have hQBase : memVal t1 (SBw n L + 2) = qbase :=
      (memVal_congr (a := SBw n L + 2) hmemG).trans hin.hQBase
    have hQTab : QTabMem t1 qbase n L u rr := by
      intro j
      rw [hmemG]
      exact hin.hQTab j
    have hU2' : memVal t1 (SBw n L + 5) = u + 2 := (memVal_congr (a := SBw n L + 5) hmemG).trans hin.hU2
    have hOne' : memVal t1 (SBw n L + 7) = 1 := (memVal_congr (a := SBw n L + 7) hmemG).trans hin.hOne
    have hNL4' : memVal t1 (SBw n L + 3) = n * L + 4 :=
      (memVal_congr (a := SBw n L + 3) hmemG).trans hin.hNL4
    have hNL8' : memVal t1 (SBw n L + 4) = n * L + 8 :=
      (memVal_congr (a := SBw n L + 4) hmemG).trans hin.hNL8
    have hCb' : memVal t1 (SBw n L + 0) = cb := (memVal_congr (a := SBw n L + 0) hmemG).trans hin.hCb
    have hGBase' : memVal t1 (SBw n L + 1) = gBase :=
      (memVal_congr (a := SBw n L + 1) hmemG).trans hin.hGBase
    have hCnt' : CntMem t1 cb (fun a => readCount g a) := by
      intro a
      rw [hmemG]
      exact hin.hCnt a
    have hAcc' : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) := by
      obtain ⟨hA1, hA2⟩ := hin.hAcc
      exact ⟨fun a => by rw [hmemG]; exact hA1 a, fun a => by rw [hmemG]; exact hA2 a⟩
    have hGmem' : GMem t1 gBase g := by
      intro j
      rw [hmemG]
      exact hin.hGMem j
    obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
      afterQ_runsW_any hLa hn hL0 hL2 hu t1 g rr cb gBase qbase hg hN2 hL2r hU2 hQBase
        hin.hQw hQTab hU2' hOne' hNL4' hNL8' hCb' hin.hCb4 hCnt' hAcc' hGBase' hin.hGw hGmem'
    have hrunB : Runs (bGateW n L) t1 t2 (1 + K2) :=
      Runs.yes (by rw [hG1]; norm_num) hrun2
    have hnL2 : 2 ≤ n * L := by
      have h1 : 1 ≤ n := hn
      have h2 := Nat.mul_le_mul h1 hL2
      simpa using h2
    refine ⟨_, _, Runs.seq hrunGS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [hout2]
    simp

/-! ## 5. The `(BND)` assembly at `SBw n L` -/

open AssemblyP1.Noisy5BLGuardRAM10 (wOK bndStage bndStage_cost_le)
open AssemblyP1.Noisy5BLGuardRAM21 (midOK allOK cost_arith)


/-- **The tail at `SBw n L`.**  With the `(BND)` bit already in `wOK` (as
`hbnd`), the tail costs at most `4006 * (nL + 1)` and outputs `midOK && hbnd`. -/
theorem tail_runsW_any {L n u B2 rb gb cb gBase qbase : ℕ} (hLa : LayoutW n L u)
    (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr)
    (hbnd : Bool) (_hbndOK : bndConjOK hn hL0 u g rr = hbnd)
    (hiff : regVal st wOK = 1 ↔ hbnd = true) :
    ∃ t K, Runs (tailCodeW n L) st t K ∧ K ≤ 4006 * (n * L + 1) ∧
      regVal t outOK = (if midOK L n u hn hL0 g rr && hbnd then 1 else 0) := by
  have hR3 := bndEqTest_runs st
  have hval3 : regVal (execBlock bndEqTest st) 7 =
      (if regVal st wOK = 1 then 1 else 0) := bndEqTest_val st
  have hmem3 : (execBlock bndEqTest st).mem = st.mem :=
    Runs.mem_eq hR3 (memSafeCode_block (by decide))
  have hN3 : regVal (execBlock bndEqTest st) 0 = n := by
    have h : ((execBlock bndEqTest st).get 0).val = n := by
      rw [run_frame hR3 (AssemblyP1.CleanRAMRegisterFrame.preserves_block 0 bndEqTest (by decide))]
      exact hin.hN
    exact h
  have hL3 : regVal (execBlock bndEqTest st) 1 = L := by
    have h : ((execBlock bndEqTest st).get 1).val = L := by
      rw [run_frame hR3 (AssemblyP1.CleanRAMRegisterFrame.preserves_block 1 bndEqTest (by decide))]
      exact hin.hL
    exact h
  have hgin : GuardInW (execBlock bndEqTest st) L n u B2 rb gb cb gBase qbase g rr :=
    GuardInW.of_mem_eq hin hmem3 hN3 hL3
  by_cases hb : hbnd = true
  · have hw1 : regVal st wOK = 1 := hiff.mpr hb
    have hne : ((execBlock bndEqTest st).get 7).val ≠ 0 := by
      rw [show ((execBlock bndEqTest st).get 7).val = regVal (execBlock bndEqTest st) 7 from rfl,
        hval3, hw1]
      norm_num
    obtain ⟨t4, K4, hR4, hK4, hout4⟩ :=
      guardMid_runsW_any (L := L) (n := n) (u := u) (B2 := B2) (rb := rb) (gb := gb) (cb := cb)
        (gBase := gBase) (qbase := qbase) (hLa := hLa) (hn := hn) (hL0 := hL0) (hL2 := hL2)
        (hu := hu) (st := execBlock bndEqTest st) (g := g) (rr := rr) (hin := hgin)
    have hout4' : regVal t4 outOK =
        (if (gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr &&
          umConjOK hn hL0 u g rr && primOK g) then 1 else 0) := hout4
    refine ⟨t4, _, Runs.seq hR3 (Runs.yes hne hR4), ?_, ?_⟩
    · exact AssemblyP1.Noisy5BLGuardRAM21.tail_cost K4 (n * L)
        (by have := hn; have := hL2; nlinarith) hK4
    · rw [hout4', hb, Bool.and_true]
      rfl
  · have hbf : hbnd = false := by
      cases h : hbnd
      · rfl
      · exact absurd h hb
    have hw1 : regVal st wOK ≠ 1 := by
      intro h
      exact hb (hiff.mp h)
    have hval0 : ((execBlock bndEqTest st).get 7).val = 0 := by
      rw [show ((execBlock bndEqTest st).get 7).val = regVal (execBlock bndEqTest st) 7 from rfl,
        hval3, ite_eq_right hw1]
    have hleaf : Runs (block [.imm outOK 0]) (execBlock bndEqTest st)
        (execBlock [Instr.imm outOK 0] (execBlock bndEqTest st)) 3 := by
      have h := AssemblyP1.CleanRAMMachine.block_runs [.imm outOK 0] (execBlock bndEqTest st)
      simpa using h
    refine ⟨_, _, Runs.seq hR3 (Runs.no hval0 hleaf), ?_, ?_⟩
    · exact AssemblyP1.Noisy5BLGuardRAM21.tail_cost 3 (n * L)
        (by have := hn; have := hL2; nlinarith) (by omega)
    · rw [fail_val]
      have hcond : (midOK L n u hn hL0 g rr && hbnd) = false := by rw [hbf, Bool.and_false]
      rw [hcond]
      rfl


/-- **The guard with `(BND)` at `SBw n L`.**  From the prepared inputs of
`GuardIn20W`, one run of `bndGuardCodeW n L` costs at most `7000 * (nL + 1)`
steps and leaves `allOK` in `outOK`. -/
theorem bndGuard_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u)
    (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    ∃ t K, Runs (bndGuardCodeW n L) st t K ∧ K ≤ 7000 * (n * L + 1) ∧
      regVal t outOK = (if allOK L n u hn hL0 g rr then 1 else 0) := by
  have hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr := hbin.toGuardInW
  obtain ⟨hreg, hmem⟩ := bndSetup20W_spec hLa st g rr hbin
  have hR0 : Runs (block (bndSetup20W n L)) st (execBlock (bndSetup20W n L) st) 63 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (bndSetup20W n L) st
    rwa [show 2 * (bndSetup20W n L).length + 1 = 63 by rw [bndSetup20W_length]] at h
  obtain ⟨t1, K1, hR1, hK1, hiff, hfr⟩ :=
    AssemblyP1.Noisy5BLGuardRAM20.bndStage_runs_frame hgate hL2 (by omega) hn hL0 g rr
      (execBlock (bndSetup20W n L) st) hreg.hN hreg.hLr hreg.hOne hreg.hZero hreg.hC0
      hreg.hL59 hreg.hBase hreg.hRb hreg.hGb hreg.hAi hreg.hBi hreg.hTwo hreg.hS0
      hreg.hOut0 hreg.hRem0 hbin.hRbW hbin.hGbW hbin.hBndW hbin.hBndDisjR hbin.hDisjG
      hbin.hReads hbin.hGenome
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
  have hbase0 : memVal (execBlock (bndSetup20W n L) st) cellN = memVal st cellN := by
    unfold memVal; rw [hmem]
  have hbaseL : memVal (execBlock (bndSetup20W n L) st) (SBw n L + 16) =
      memVal st (SBw n L + 16) := by
    unfold memVal; rw [hmem]
  have hmem0 : memVal t1 cellN = n :=
    (memVal_frame hfr (lt_pow_width (by norm_num))
      (Or.inl (by have h := hbin.hLow; simp only [cellN]; omega))).trans
      (hbase0.trans hbin.hMem0)
  have hmemL : memVal t1 (SBw n L + 16) = L :=
    (memVal_frame hfr (SBw_add_lt_width hLa (by norm_num))
      (Or.inl (by have := hbin.hSB; omega))).trans (hbaseL.trans hbin.hMemL)
  have hR2' : Runs (block (ldList (guardLdW n L))) t1
      (execBlock (ldList (guardLdW n L)) t1) 9 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (ldList (guardLdW n L)) t1
    rw [show 2 * (ldList (guardLdW n L)).length + 1 = 9 by
      rw [ldList_length, guardLdW_length]] at h
    exact h
  obtain ⟨hN2, hL2', _hmem2⟩ := guardLdW_spec hLa t1 hmem0 hmemL
  have hwOK2 : regVal (execBlock (ldList (guardLdW n L)) t1) wOK = regVal t1 wOK := by
    show ((execBlock (ldList (guardLdW n L)) t1).get wOK).val = (t1.get wOK).val
    rw [run_frame hR2' (ldList_preserves (guardLdW n L) (r := wOK) (by decide)
      (by simp [guardLdW]; decide))]
  have hgin : GuardInW (execBlock (ldList (guardLdW n L)) t1) L n u B2 rb gb cb gBase qbase g rr :=
    GuardInW.of_frame hbin.toGuardInW hfr hbin.hLow hbin.hSB hbin.hBndW hbin.hBndDisjR
      hbin.hDisjG hbin.hRbW hbin.hGbW hbin.hGw hbin.hCbOut hbin.hAcc4Out hbin.hAcc8Out
      hbin.hAccW hbin.hQOut hin.hQw hbin.hGBaseOut hN2 hL2'
  obtain ⟨t2, K2, hR2, hK2, hout2⟩ :=
    tail_runsW_any hLa hn hL0 hL2 hu (execBlock (ldList (guardLdW n L)) t1) g rr hgin
      (bndConjOK hn hL0 u g rr) rfl (by rw [hwOK2]; exact hiff)
  refine ⟨t2, _, Runs.seq hR0 (Runs.seq hR1 (Runs.seq hR2' hR2)), ?_, ?_⟩
  · exact cost_arith K1 K2 (n * L)
      (by rwa [show 2944 * (n * L) = 2944 * n * L by ring]) hK2
  · rw [hout2]
    rfl

/-! ## 6. The `(S)` branch at `SBw n L` -/

open AssemblyP1.Noisy5BLGuardRAM22 (rSetA rSetV rSetB memVal_lt mov_regVal
  mem_eq_of_memVal_eq testL17 testL17_length testL17_runs testL17_val rLt SupIn.of_mem_eq)
open AssemblyP1.Noisy5BLGuardRAM18 (sConjCode sConj_runs sConj_runsW)
open AssemblyP1.Noisy5BLGuardRAM23 (vumFits_at_u34_of_gateSmall)
open AssemblyP1.Noisy5BLGuardRAM24 (GateFacts.of_gateSmall)
open AssemblyP1.Noisy5BLGuardQ7 (SconjSmall gateSmall)


/-- **The `(S)` chain at `u + 34` from `SBw n L`.** -/
theorem sBranch_runsW_any {L n u B2 rb gb cb : ℕ} (hLa : LayoutW n L u) (hn : 0 < n)
    (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (h17 : L ≤ 17)
    (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hGenW : gb + L ≤ 2 ^ width n L) (hReadW : rb + n * L + L < 2 ^ width n L)
    (hin : AssemblyP1.Noisy5BLGuardRAM15.SupIn st L n u B2 rb gb g rr)
    (hNr : regVal st 0 = n)
    (hCb : memVal st (SBw n L + 0) = cb) (hCb4 : cb + 4 ≤ 2 ^ width n L)
    (hCb1 : 1 < cb)
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hAccW : n * L + 12 < 2 ^ width n L)
    (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (sBranchCodeW n L) st t K ∧ K ≤ 200000 * (n * L + 1) ∧
      regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0) := by
  have hrun0 : Runs (block (bumpUW n L)) st (execBlock (bumpUW n L) st) 17 :=
    bumpUW_runs st
  have hCbW : cb < 2 ^ width n L := by omega
  obtain ⟨hm1, hV2, h17r, hL1, hN1, hframe⟩ :=
    bumpUW_spec hLa st hin.hU hUw hCb hCbW
  have hin34 : AssemblyP1.Noisy5BLGuardRAM15.SupIn (execBlock (bumpUW n L) st) L n
      (u + 34) B2 rb gb g rr := by
    refine ⟨?_, hin.h8r, hin.h8g, ?_, ?_, ?_, hm1, ?_, ?_, ?_⟩
    · rw [hL1]; exact hin.hL
    · intro i j
      have hiLj : i.val * L + j.val < n * L := by
        have h1 : i.val * L + j.val < i.val * L + L := by have := j.isLt; omega
        have h2 : i.val * L + L = (i.val + 1) * L := by ring
        have h3 : (i.val + 1) * L ≤ n * L :=
          Nat.mul_le_mul_right L (by have := i.isLt; omega)
        rw [h2] at h1
        exact lt_of_lt_of_le h1 h3
      rw [mem_eq_of_memVal_eq (hframe (rb + i.val * L + j.val)
        (by omega) (by have := hin.h8r; omega))]
      exact hin.hReads i j
    · intro j
      rw [mem_eq_of_memVal_eq (hframe (gb + j.val) (by have hj := j.isLt; omega)
        (by have := hin.h8g; omega))]
      exact hin.hGenome j
    · rw [hframe 0 (lt_pow_width (by norm_num)) (by norm_num)]
      exact hin.hN
    · rw [hframe 2 (lt_pow_width (by norm_num)) (by norm_num)]
      exact hin.hB2
    · rw [hframe 3 (lt_pow_width (by norm_num)) (by norm_num)]
      exact hin.hRb
    · rw [hframe 4 (lt_pow_width (by norm_num)) (by norm_num)]
      exact hin.hGb
  have hCnt0 : CntMem (execBlock (bumpUW n L) st) cb (fun a => readCount g a) := by
    intro a
    rw [mem_eq_of_memVal_eq (hframe (cb + a.val) (by have := hCb4; omega)
      (by have := hCb1; omega))]
    exact hCnt a
  have hAcc0 : AccMem (execBlock (bumpUW n L) st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hAcc
    constructor
    · intro a
      have hNL2 : 2 ≤ n * L := Nat.mul_le_mul hn hL2
      rw [mem_eq_of_memVal_eq (hframe (n * L + 4 + a.val)
        (by have := a.isLt; omega) (by have := a.isLt; omega))]
      exact hA1 a
    · intro a
      have hNL2 : 2 ≤ n * L := Nat.mul_le_mul hn hL2
      rw [mem_eq_of_memVal_eq (hframe (n * L + 8 + a.val)
        (by have := a.isLt; omega) (by have := a.isLt; omega))]
      exact hA2 a
  have hfits : AssemblyP1.Noisy5BLGuardRAM2.VumFits n L (u + 34) rr g :=
    vumFits_at_u34_of_gateSmall_any hgateS hL2 rr g
  obtain ⟨t, K, hrunS, hK, hout⟩ :=
    sConj_runsW_any hn hL0 hL2 (execBlock (bumpUW n L) st) g rr cb
      (GateFacts.of_gateSmall hgateS hL2 (by omega)) (by omega) h17 B2 rb gb
      hB2def hGenW hReadW hin34 (hN1.trans hNr) hV2 h17r hCb4 hCnt0 hAcc0 hfits
  refine ⟨t, 1 + 17 + K, Runs.seq hrun0 hrunS, ?_, hout⟩
  have hNL : n ≤ n * L := by
    have : 1 ≤ L := by omega
    exact Nat.le_mul_of_pos_right n this
  have hLm : L * (974 * n + 7222) ≤ 17 * (974 * n + 7222) :=
    Nat.mul_le_mul_right _ h17
  have hLm' : 17 * (974 * n + 7222) = 16558 * n + 122774 := by ring
  rw [hLm'] at hLm
  omega

/-- **The `L`-conditional guard at `SBw n L`.** -/
theorem lGuard_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u)
    (hgate : gate L u n = true) (hgateS : gateSmall L (u + 34) n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : AssemblyP1.Noisy5BLGuardRAM15.SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (lGuardCodeW n L) st t K ∧ K ≤ 400000 * (n * L + 1) ∧
      regVal t outOK = (if L ≤ 17 then
          (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)
        else (if allOK L n u hn hL0 g rr then 1 else 0)) := by
  have hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr := hbin.toGuardInW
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
  have hsup0 : AssemblyP1.Noisy5BLGuardRAM15.SupIn (execBlock testL17 st) L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem0
      (AssemblyP1.Noisy5BLGuardRAM2.regVal_execBlock_of_preserves testL17 st 1 (by decide))
  have hCb0 : memVal (execBlock testL17 st) (SBw n L + 0) = cb := by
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
      sBranch_runsW_any hLa hn hL0 hL2 hu3 h17 hgateS (execBlock testL17 st) g rr hB2def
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
      bndGuard_runsW_any hLa hn hL0 hL2 hu3 hgate (execBlock testL17 st) g rr hbin0
    refine ⟨t, 1 + 5 + (1 + K), Runs.seq hrun0 (Runs.no hzero' hrun1), ?_, ?_⟩
    · omega
    · rw [hout1, ite_eq_right h17]


/-- **The large-`L` branch at `SBw n L`.** -/
theorem bigCode_runsW_any {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hgate : gate L u n = true)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hsup : AssemblyP1.Noisy5BLGuardRAM15.SupIn st L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hUw : u + 34 < 2 ^ width n L) (h18 : 18 ≤ L) :
    ∃ t K, Runs (bigCodeW n L) st t K ∧ K ≤ 800000 * (n * L + 1) ∧
      regVal t outOK = (if AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  have hin : GuardInW st L n u B2 rb gb cb gBase qbase g rr := hbin.toGuardInW
  have hgateS : gateSmall L (u + 34) n = true :=
    AssemblyP1.Noisy5BLGuardRAM26.gateSmall_at_u34_of_gate hgate hL2
  have hrun0 : Runs (block (ldList (uSetupW n L))) st
      (execBlock (ldList (uSetupW n L)) st) 13 := by
    have h := AssemblyP1.CleanRAMMachine.block_runs (ldList (uSetupW n L)) st
    rw [show 2 * (ldList (uSetupW n L)).length + 1 = 13 by
      rw [ldList_length, uSetupW_length]] at h
    exact h
  obtain ⟨hOne, hSumB, hSqB, hmem0⟩ := uSetupW_spec hLa st hin
  have hN0 : regVal (execBlock (ldList (uSetupW n L)) st) rN = n :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun0
      (ldList_preserves (uSetupW n L) (r := rN) (by decide)
        (by simp [uSetupW]; decide))).trans hin.hN
  have hL0r : regVal (execBlock (ldList (uSetupW n L)) st) rL = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrun0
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
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunU AssemblyP1.Noisy5BLGuardRAM26.uCode_preserves_zero_one.1).trans hN0
  have hL1 : regVal t1 rL = L :=
    (AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hrunU AssemblyP1.Noisy5BLGuardRAM26.uCode_preserves_zero_one.2).trans hL0r
  have hmem : t1.mem = st.mem := hmem1.trans hmem0
  have hbin1 : GuardIn20W t1 L n u B2 rb gb cb gBase qbase bndBase g rr :=
    GuardIn20W.of_mem_eq hbin hmem hN1 hL1
  have hsup1 : AssemblyP1.Noisy5BLGuardRAM15.SupIn t1 L n u B2 rb gb g rr :=
    SupIn.of_mem_eq hsup hmem (hL1.trans hin.hL.symm)
  cases hu : AssemblyP1.Noisy5BLGuardExact.uOK rr with
  | false =>
    have hz : (t1.get outOK).val = 0 := hOK.trans (by simp [hu])
    have hrunB : Runs (.branch outOK (lGuardCodeW n L) failCode) t1
        (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hz (fail_runs t1)
    refine ⟨_, _, Runs.seq hrun0 (Runs.seq hrunU hrunB), by omega, ?_⟩
    rw [fail_val]
    have hpsi : ¬ AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr = true := by
      intro hp
      have := (AssemblyP1.Noisy5BLGuardRAM24.psiOK_big_iff hn hL0 hL2 u g rr h18).mp hp
      rw [hu] at this
      exact Bool.noConfusion this.2
    rw [ite_eq_right hpsi]
  | true =>
    have ho : (t1.get outOK).val = 1 := hOK.trans (by simp [hu])
    obtain ⟨t2, K, hrunL, hKL, hout⟩ :=
      lGuard_runsW_any hLa hn hL0 hL2 hu3 hgate hgateS t1 g rr hB2def hbin1 hsup1 hCb1 hUw
    have hrunB : Runs (.branch outOK (lGuardCodeW n L) failCode) t1 t2 (1 + K) :=
      Runs.yes (by rw [ho]; norm_num) hrunL
    refine ⟨t2, 1 + 13 + (1 + 111 + (1 + K)), Runs.seq hrun0 (Runs.seq hrunU hrunB),
      by omega, ?_⟩
    rw [hout, ite_eq_right (by omega)]
    have hiff : AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr = true ↔
        allOK L n u hn hL0 g rr = true := by
      rw [AssemblyP1.Noisy5BLGuardRAM24.psiOK_big_iff hn hL0 hL2 u g rr h18]
      simp [hu]
    exact (AssemblyP1.Noisy5BLGuardRAM11.if_eq_if hiff).symm


end AssemblyP1.Noisy5BLGuardVUMChain33
