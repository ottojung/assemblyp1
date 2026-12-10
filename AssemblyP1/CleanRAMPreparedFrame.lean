import AssemblyP1.CleanRAMPreparedEval
import AssemblyP1.CleanRAMNearCall

/-! The prepared score/filter code cannot overwrite the caller spill base. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMPreparedFrame
open CleanRAMMachine CleanRAMRegisterFrame CleanRAMSpill CleanRAMArithmetic CleanRAMDecode
open CleanRAMNearCall CleanRAMSpillCall
open CleanRAMCopy (Outside)

theorem spill_base_preserved : preserves 31 CleanRAMPreparedEval.code := by
  simp [preserves,preservesInstr,block,saveCode,restoreCode,saveCell,restoreCell,addr,
    CleanRAMNearScoreSetup.code,CleanRAMNearScoreSetup.regs,CleanRAMNearScoreSetup.init,
    CleanRAMNearGrid.acode,
    CleanRAMMinimum.init,CleanRAMMinimum.compareCount,CleanRAMMinimum.advancePair,CleanRAMMinimum.body,CleanRAMMinimum.code,
    CleanRAMFilter.tolerance,CleanRAMFilter.withinCode,CleanRAMFilter.lengthGuard,CleanRAMFilter.lengthCode,
    CleanRAMWithinScan.loadPair,CleanRAMWithinScan.advancePair,CleanRAMWithinScan.normalize,CleanRAMWithinScan.body,CleanRAMWithinScan.code,
    CleanRAMPassesPairs.minSetup,CleanRAMPassesPairs.lenSetup,CleanRAMPassesPairs.code,
    CleanRAMSparseAccum.step,CleanRAMSparseAccum.body,CleanRAMSparseAccum.code,
    CleanRAMFinalScore.check,CleanRAMFinalScore.compute,CleanRAMFinalScore.negative,CleanRAMFinalScore.positive,CleanRAMFinalScore.code,
    CleanRAMScoreCompose.scoreCode,
    CleanRAMScoreReady.setup,CleanRAMScoreReady.code,
    CleanRAMSelection.mixed,CleanRAMSelection.compareCode,CleanRAMSelection.chooseCode,CleanRAMSelection.replaceInstrs,CleanRAMSelection.code,
    CleanRAMScoreSelection.code,
    CleanRAMCopy.bodyInstrs,CleanRAMCopy.body,CleanRAMCopy.code,
    CleanRAMWinnerCopy.setup,CleanRAMWinnerCopy.copyCode,CleanRAMWinnerCopy.code,
    CleanRAMScoreCopy.savedRegs,CleanRAMScoreCopy.code,
    CleanRAMPreparedEval.code,
    CleanRAMNumeric.Arith.instr]

#print axioms spill_base_preserved

/-- Once the prepared inputs are established after saving the caller,
the actual prepared code and its memory frame suffice for a complete
save/evaluate/restore run. The caller spill cells cannot be changed
by the evaluator, including its score-copy branch. -/
theorem wrapped_prepared_runs {w : ℕ} (s : State w) (spill dst C L : ℕ)
    (P : State w → Prop) (hL : 2≤L)
    (hb : regVal s 31=spill) (hfit : spill+20<2^w)
    (hsep : dst+C ≤ spill)
    (hbody : ∀ u : State w,
      (∀ r : Reg,r≠30 → u.get r=s.get r) →
      (∀ a : Word w,a.val<spill+9 ∨ spill+20≤a.val → u.mem a=s.mem a) →
      u.bits=s.bits →
      ∃ v k, Runs CleanRAMPreparedEval.code u v k ∧ P v ∧
        (∀ a : Word w,Outside a spill 2 → Outside a dst C → v.mem a=u.mem a) ∧
        v.bits=u.bits ∧ k≤400*L) :
    ∃ t v k,Runs (CleanRAMNearCall.code CleanRAMPreparedEval.code) s t k ∧ P v ∧
      (∀ r : Reg,(10≤r.val ∧ r.val≤19) ∨ r=23 → t.get r=s.get r) ∧
      (∀ r : Reg,24≤r.val → r.val≤27 → t.get r=v.get r) ∧
      t.mem=v.mem ∧
      (∀ a : Word w,Outside a spill 20 → Outside a dst C → t.mem a=s.mem a) ∧
      t.bits=s.bits ∧ regVal t 31=spill ∧ k≤490*L := by
  let Q := fun v : State w => P v ∧
    (∀ a : Word w,Outside a spill 20 → Outside a dst C → v.mem a=s.mem a) ∧
    v.bits=s.bits
  have hc : ∀ u : State w, Saved s u spill 9 controllerRegs →
      (∀ r,r≠30 → u.get r=s.get r) →
      (∀ a : Word w,a.val<spill+9 ∨ spill+20≤a.val → u.mem a=s.mem a) →
      u.bits=s.bits →
      ∃ v k,Runs CleanRAMPreparedEval.code u v k ∧ k≤400*L ∧
        Saved s v spill 9 controllerRegs ∧ regVal v 31=spill ∧ Q v := by
    intro u hs hr hm hbits
    obtain ⟨v,k,hv,hP,hframe,hvb,hk⟩ := hbody u hr hm hbits
    refine ⟨v,k,hv,hk,?_,?_,hP,?_,hvb.trans hbits⟩
    · intro j
      have hj : j.val<11 := j.isLt
      have ha : spill+9+j.val<2^w := by omega
      have e := encode_exact w (spill+9+j.val) ha
      rw [hframe _ (by unfold Outside; rw [e]; omega)
        (by unfold Outside; rw [e]; omega)]
      exact hs j
    · exact (congrArg Fin.val (run_frame hv spill_base_preserved)).trans
        ((congrArg Fin.val (hr 31 (by decide))).trans hb)
    · intro a h1 h2
      have h1' : Outside a spill 2 := by unfold Outside at *; omega
      have h3 : a.val<spill+9 ∨ spill+20≤a.val := by unfold Outside at h1; omega
      exact (hframe a h1' h2).trans (hm a h3)
  obtain ⟨t,v,k,ht,hQ,hr,hi,hm,hbits,hb',hk⟩ :=
    near_call_runs s spill CleanRAMPreparedEval.code (400*L) Q hb hfit hc
  refine ⟨t,v,k,ht,hQ.1,hr,hi,hm,?_,hbits.trans hQ.2.2,hb',by omega⟩
  intro a ha hd
  rw [hm]
  exact hQ.2.1 a ha hd

#print axioms wrapped_prepared_runs
end AssemblyP1.CleanRAMPreparedFrame
