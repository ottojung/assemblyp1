import AssemblyP1.Noisy5BLGuardRAM19

/-!
# Re-threading `3 <= u` through the operational chain: `RAM19`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

After `AssemblyP1/Noisy5BLGuardVUM.lean` proved the `(V)`/`(UM)` stage at
every exponent, the `6 <= u` binders above it are wider than the mathematics:

* `afterQ_runs_any`: `afterQ_runs` at `3 <= u`.  Its only uses of `6 <= u`
  were `qCode_runs` and `afterVum_runs`, both of which need `3 <= u`
  (`Noisy5BLGuardRAM6.qCode_runs`, `Noisy5BLGuardRAM19.afterVum_runs`).
* `guardMid_runs_any`: `guardMid_runs` at `3 <= u`; its only use of
  `6 <= u` is `afterQ_runs`.

Both keep the original statements, costs (`3400 (n L) + 4000`,
`4000 (n L + 1)`) and output bits.  The modules above `Noisy5BLGuardRAM19`
still declare `6 <= u`; see the q61 note for the exact remaining sites.
E43 stays OPEN.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardVUMChain

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (encode_inj encode_ne CntMem AccMem
  regVal_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem primCode_runs)
open AssemblyP1.Noisy5BLGuardRAM2 (vumCode_runs imm_val load_val bin_add_val bin_mul_val bin_sub_val)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ gateCode_runs)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM6 (memSafeCode memSafeCode_block QTabMem execBlock_append qCode_runs)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def load_memVal)
open AssemblyP1.ResearchQuestions (DNARead)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum primOK vConjOK umConjOK qConjOK)
open AssemblyP1.Noisy5BLGuardPsi (GQ gate gate_eq_true_iff ceilLog2)
open AssemblyP1.Noisy5BLGuardRAM18 (bit_eq_zero_of_eq_false bit_eq_one_of_eq_true)
open AssemblyP1.Noisy5BLGuardRAM16 (memVal_congr)
open AssemblyP1.Noisy5BLGuardRAM19

/-! ## 1. `afterQ` and `guardMid` at `3 <= u` -/

theorem afterQ_runs_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb gBase qbase : ℕ)
    (hgate : gate L u n = true)
    (hN : regVal st 0 = n) (hLr : regVal st 1 = L) (hU : regVal st 2 = u)
    (hQBase : memVal st (SB + 2) = qbase)
    (hQw : qbase + 9 * GQ u < 2 ^ width n L)
    (hQTab : QTabMem st qbase n L u rr)
    (hU2 : memVal st (SB + 5) = u + 2) (hOne : memVal st (SB + 7) = 1)
    (hNL4 : memVal st (SB + 3) = n * L + 4) (hNL8 : memVal st (SB + 4) = n * L + 8)
    (hCb : memVal st (SB + 0) = cb) (hcb4 : cb + 4 ≤ 2 ^ width n L)
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hGBase : memVal st (SB + 1) = gBase) (hGw : gBase + 2 * L < 2 ^ width n L)
    (hGmem : GMem st gBase g) :
    ∃ t K, Runs afterQ st t K ∧ K ≤ 3400 * (n * L) + 4000 ∧
      regVal t outOK = (if (qConjOK hn u rr && vConjOK hn (u + 2) g rr &&
        umConjOK hn hL0 u g rr && primOK g) then 1 else 0) := by
  obtain ⟨hBase, hmem⟩ := qSetup_spec st hQBase
  have hrunQS : Runs (block (ldList qSetup)) st (execBlock (ldList qSetup) st) 5 := by
    have h := block_runs (ldList qSetup) st
    rw [show 2 * (ldList qSetup).length + 1 = 5 by
      rw [ldList_length, qSetup_length]] at h
    exact h
  have hN1 : regVal (execBlock (ldList qSetup) st) 0 = n :=
    (regVal_of_preserves hrunQS
      (ldList_preserves qSetup (r := 0) (by decide) (by decide))).trans hN
  have hL1 : regVal (execBlock (ldList qSetup) st) 1 = L :=
    (regVal_of_preserves hrunQS
      (ldList_preserves qSetup (r := 1) (by decide) (by decide))).trans hLr
  have hU1 : regVal (execBlock (ldList qSetup) st) 2 = u :=
    (regVal_of_preserves hrunQS
      (ldList_preserves qSetup (r := 2) (by decide) (by decide))).trans hU
  have hQTab1 : QTabMem (execBlock (ldList qSetup) st) qbase n L u rr := by
    intro j
    unfold QTabMem at hQTab
    rw [hmem]
    exact hQTab j
  obtain ⟨t1, K1, hrun1, hOK1, hK1, hK1le⟩ :=
    qCode_runs (execBlock (ldList qSetup) st) rr hgate hL2 (by omega) hn hN1 hL1 hU1 hBase hQw hQTab1
  have hN1' : regVal t1 0 = n :=
    (regVal_of_preserves hrun1 (qCode6_preserves (r := 0) (by decide))).trans hN1
  have hL1' : regVal t1 1 = L :=
    (regVal_of_preserves hrun1 (qCode6_preserves (r := 1) (by decide))).trans hL1
  have hmemQ : t1.mem = st.mem :=
    (AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 qCode6_memSafe).trans hmem
  cases hq : qConjOK hn u rr with
  | false =>
    have hQ0 : (t1.get qOK).val = 0 := hOK1.trans (bit_eq_zero_of_eq_false hq)
    have hrunB : Runs bQ t1 (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hQ0 (fail_runs t1)
    refine ⟨_, _, Runs.seq hrunQS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [fail_val]
    simp
  | true =>
    have hQ1 : (t1.get qOK).val = 1 := hOK1.trans (bit_eq_one_of_eq_true hq)
    have hU2' : memVal t1 (SB + 5) = u + 2 := (memVal_congr (a := SB + 5) hmemQ).trans hU2
    have hOne' : memVal t1 (SB + 7) = 1 := (memVal_congr (a := SB + 7) hmemQ).trans hOne
    have hNL4' : memVal t1 (SB + 3) = n * L + 4 := (memVal_congr (a := SB + 3) hmemQ).trans hNL4
    have hNL8' : memVal t1 (SB + 4) = n * L + 8 := (memVal_congr (a := SB + 4) hmemQ).trans hNL8
    have hCb' : memVal t1 (SB + 0) = cb := (memVal_congr (a := SB + 0) hmemQ).trans hCb
    have hGBase' : memVal t1 (SB + 1) = gBase := (memVal_congr (a := SB + 1) hmemQ).trans hGBase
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
        have h := (gate_eq_true_iff L u n).mp hgate
        have hpos : 0 < 10 ^ 7 * L := Nat.mul_pos (by norm_num) (by omega)
        have h2 : u + ceilLog2 L + 3 ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) := by
          calc u + ceilLog2 L + 3 = 1 * (u + ceilLog2 L + 3) := by ring
            _ ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) := Nat.mul_le_mul_right _ hpos
        omega
      calc u ≤ n := h1
        _ = n * 1 := by ring
        _ ≤ n * L := Nat.mul_le_mul_left n (by omega)
    obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
      afterVum_runs hn hL0 hL2 (by omega) t1 g rr cb gBase hgate hN1' hL1' hU2' hOne'
        hNL4' hNL8' hCb' hcb4 hCnt' hAcc' hGBase' hGw hGmem'
    have hrunB : Runs bQ t1 t2 (1 + K2) :=
      Runs.yes (by rw [hQ1]; norm_num) hrun2
    refine ⟨_, _, Runs.seq hrunQS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [hout2]
    simp

set_option maxHeartbeats 1600000 in
theorem guardMid_runs_any {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (B2 rb gb cb gBase qbase : ℕ) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) :
    ∃ t K, Runs guardMidCode st t K ∧ K ≤ 4000 * (n * L + 1) ∧
      regVal t outOK = (if (gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr &&
        umConjOK hn hL0 u g rr && primOK g) then 1 else 0) := by
  obtain ⟨h2, hmem⟩ := gateSetup_spec st hin.hU
  have hrunGS : Runs (block (ldList gateSetup)) st (execBlock (ldList gateSetup) st) 5 := by
    have h := block_runs (ldList gateSetup) st
    rw [show 2 * (ldList gateSetup).length + 1 = 5 by
      rw [ldList_length, gateSetup_length]] at h
    exact h
  have hN1 : regVal (execBlock (ldList gateSetup) st) 0 = n :=
    (regVal_of_preserves hrunGS
      (ldList_preserves gateSetup (r := 0) (by decide) (by decide))).trans hin.hN
  have hL1 : regVal (execBlock (ldList gateSetup) st) 1 = L :=
    (regVal_of_preserves hrunGS
      (ldList_preserves gateSetup (r := 1) (by decide) (by decide))).trans hin.hL
  obtain ⟨t1, K1, hrun1, hOK1, hK1, hK1le⟩ :=
    gateCode_runs (execBlock (ldList gateSetup) st) (by omega) hL2 hN1 hL1 h2
  have hmemG : t1.mem = st.mem :=
    (AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 gateCode_memSafe).trans hmem
  have hN2 : regVal t1 0 = n :=
    (regVal_of_preserves hrun1 (gateCode_preserves (by decide))).trans hN1
  have hL2r : regVal t1 1 = L :=
    (regVal_of_preserves hrun1 (gateCode_preserves (by decide))).trans hL1
  have hU2 : regVal t1 2 = u :=
    (regVal_of_preserves hrun1 (gateCode_preserves (by decide))).trans h2
  cases hg : gate L u n with
  | false =>
    have hG0 : (t1.get gOK).val = 0 :=
      hOK1.trans (by rw [hg]; rfl)
    have hrunB : Runs bGate t1 (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hG0 (fail_runs t1)
    refine ⟨_, _, Runs.seq hrunGS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [fail_val]
    simp
  | true =>
    have hG1 : (t1.get gOK).val = 1 :=
      hOK1.trans (by rw [hg]; rfl)
    have hQBase : memVal t1 (SB + 2) = qbase :=
      (memVal_congr (a := SB + 2) hmemG).trans hin.hQBase
    have hQTab : QTabMem t1 qbase n L u rr := by
      intro j
      rw [hmemG]
      exact hin.hQTab j
    have hU2' : memVal t1 (SB + 5) = u + 2 := (memVal_congr (a := SB + 5) hmemG).trans hin.hU2
    have hOne' : memVal t1 (SB + 7) = 1 := (memVal_congr (a := SB + 7) hmemG).trans hin.hOne
    have hNL4' : memVal t1 (SB + 3) = n * L + 4 := (memVal_congr (a := SB + 3) hmemG).trans hin.hNL4
    have hNL8' : memVal t1 (SB + 4) = n * L + 8 := (memVal_congr (a := SB + 4) hmemG).trans hin.hNL8
    have hCb' : memVal t1 (SB + 0) = cb := (memVal_congr (a := SB + 0) hmemG).trans hin.hCb
    have hGBase' : memVal t1 (SB + 1) = gBase :=
      (memVal_congr (a := SB + 1) hmemG).trans hin.hGBase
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
      afterQ_runs_any hn hL0 hL2 hu t1 g rr cb gBase qbase hg hN2 hL2r hU2 hQBase
        hin.hQw hQTab hU2' hOne' hNL4' hNL8' hCb' hin.hCb4 hCnt' hAcc' hGBase' hin.hGw hGmem'
    have hrunB : Runs bGate t1 t2 (1 + K2) :=
      Runs.yes (by rw [hG1]; norm_num) hrun2
    have hnL2 : 2 ≤ n * L := by
      have h1 : 1 ≤ n := hn
      have h2 := Nat.mul_le_mul h1 hL2
      simpa using h2
    refine ⟨_, _, Runs.seq hrunGS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [hout2]
    simp

end AssemblyP1.Noisy5BLGuardVUMChain
