import AssemblyP1.CleanRAMMainController

/-! Capped decoding and guard dispatch, on the unchanged explicit input.
The decoder cannot force reading an arbitrarily long rejected exponent. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMBaseController
open ResearchQuestions CleanExplicitOutput CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMNumeric CleanRAMRegisterFrame CleanRAMReturn CleanRAMMainPrepared
open CleanLinearRuntime CleanFullEstimator CleanBinaryInput CleanExecutableShortcut
open CleanExecutableContract CleanConcreteComposition CleanRealizableGuard CleanWeightedRealizer CleanGuardSuccess
variable {n L : ℕ}

def mainRule : MainRule := CleanMainComposition.main (CleanNearIndex.indexer minStart) (guarded graphPrep) realize

def setup : List Arith := [.imm 5 1,.bin .add 0 30 5,.imm 1 0]
def guardSetup : List Arith :=
  [.imm 5 64,.bin .mul 7 26 5,.bin .lt 7 30 7,.imm 5 1,.bin .sub 7 5 7,
   .bin .lt 8 1 0,.bin .mul 29 7 8,.imm 5 4,.bin .add 9 1 5]
def fallbackCode : Code := .seq (.prim (.mov 27 26)) CleanRAMReturn.fallbackCode
def dispatch : Code := .branch 29 CleanRAMMainController.code fallbackCode
def code : Code := .seq (block (setup.map Arith.instr))
  (.seq CleanRAMDecode.code (.seq (block (guardSetup.map Arith.instr)) dispatch))

theorem decoder_preserves (r : Reg) (_h0 : r≠0) (h1 : r≠1) (h2 : r≠2) (h3 : r≠3)
    (h4 : r≠4) (h6 : r≠6) : preserves r CleanRAMDecode.code := by
  simp [CleanRAMDecode.code,CleanRAMDecode.setup,CleanRAMDecode.body,CleanRAMDecode.advance,
    CleanRAMDecode.clamp,block,preserves,preservesInstr,h1,h2,h3,h4,h6]

theorem fallback_runs (s : State (width n L)) (hL : 2≤L) (h26 : regVal s 26=L) :
    ∃ t,Runs fallbackCode s t (8*L+15) ∧ Returned t (CleanStatisticalTheorem.fallback L) ∧ t.bits=s.bits := by
  have hfit := CleanRAMLocalCertificate.input_width n L hL
  let u := (Instr.mov 27 26).exec s
  obtain ⟨t,ht,hret,htb⟩ := CleanRAMReturn.fallback_runs u L h26 (by omega) hfit.2.2.2.1 (by omega)
  refine ⟨t,?_,hret,htb⟩
  have he : 1+1+(8*L+13)=8*L+15 := by omega
  rw [←he]
  exact Runs.seq (Runs.prim (.mov 27 26) s) ht

set_option maxHeartbeats 1500000 in
theorem base_runs (s : State (width n L)) (r : Input n L)
    (hL : 2≤L) (hn : 0<n) (h30 : regVal s 30=n) (h26 : regVal s 26=L)
    (hin : CleanRAMInput.InputRegion s 0 r)
    (hbs : s.bits=[] ∨ ∃ bs,s.bits=true::bs) :
    ∃ t k,Runs code s t k ∧
      k≤(6*513*(workK+6)+543*(workK+2)+266100)*n*L+2700 ∧
      Returned t (baseBits mainRule L n s.bits (readAt r)) ∧
      t.bits=s.bits.drop (decodeCapped n s.bits).2 := by
  obtain ⟨hfit,hprod,hnfit,hLfit,h4⟩ := CleanRAMLocalCertificate.input_width n L hL
  have hbig := filter_bound_fit n L hL
  have h64 : 64*L<2^width n L := by nlinarith
  have hn5 : n+5<2^width n L := by nlinarith
  have hs : Safe (width n L) setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h30,
      show n+1<2^width n L by omega,show 1<2^width n L by omega,show 0<2^width n L by omega]
  obtain ⟨a,ha,hav,ham,hab⟩ := block_refines setup s hs
  have ha0 : regVal a 0=n+1 := by rw [hav]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h30]
  have ha1 : regVal a 1=0 := by rw [hav]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst]
  have ha30 : regVal a 30=n := by rw [hav]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,h30]
  have ha26 : regVal a 26=L := by rw [hav]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,h26]
  obtain ⟨b,j,hb,hb1,hbb,hbm,hj⟩ := code_runs n a hfit ha0 ha1
  let v := (decodeCapped n s.bits).1
  have hv : regVal b 1=v := by rw [hb1,hab]
  have hvc : v≤n+1 := by unfold v; rw [decodeCapped_value]; exact min_le_right _ _
  have hbu (q : Reg) (hp : preserves q CleanRAMDecode.code) : regVal b q=regVal a q :=
    congrArg Fin.val (run_frame hb hp)
  have hb30 := (hbu 30 (decoder_preserves 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans ha30
  have hb26 := (hbu 26 (decoder_preserves 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans ha26
  have hb0 : regVal b 0=n+1 := by
    have hp : preserves 0 CleanRAMDecode.code := by
      simp [CleanRAMDecode.code,CleanRAMDecode.setup,CleanRAMDecode.body,CleanRAMDecode.advance,
        CleanRAMDecode.clamp,block,preserves,preservesInstr]
    exact (hbu 0 hp).trans ha0
  have hg : Safe (width n L) guardSetup (regVal b) := by
    simp [guardSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hb30,hb26,hb0,hv,
      show 64<2^width n L by omega,show L*64<2^width n L by omega,
      show 1<2^width n L by omega,show 4<2^width n L by omega,show v+4<2^width n L by omega]
    split_ifs <;> omega
  obtain ⟨c,hc,hcv,hcm,hcb⟩ := block_refines guardSetup b hg
  have hc30 : regVal c 30=n := by rw [hcv]; simp [guardSetup,calculate,Arith.update,Arith.dst,hb30]
  have hc26 : regVal c 26=L := by rw [hcv]; simp [guardSetup,calculate,Arith.update,Arith.dst,hb26]
  have hc9 : regVal c 9=v+4 := by rw [hcv]; simp [guardSetup,calculate,Arith.update,Arith.dst,Arith.result,natEval,hv]
  have hc29 : regVal c 29=(if MainGuard L n v then 1 else 0) := by
    rw [hcv]
    simp [guardSetup,calculate,Arith.update,Arith.dst,Arith.result,natEval,hb30,hb26,hb0,hv,MainGuard,Nat.mul_comm]
    split_ifs <;> omega
  have hcin : CleanRAMInput.InputRegion c 0 r := by
    intro i q; rw [hcm,hbm,ham]; exact hin i q
  have hj' : j≤18*(n+2)+12 := by
    rw [hab] at hj
    have h := confidence_reads_le n hn s.bits hbs
    omega
  have hcb' : c.bits=s.bits.drop (decodeCapped n s.bits).2 := by rw [hcb,hbb,hab]
  unfold baseBits baseRuleExec
  change ∃ t k, Runs code s t k ∧ _ ∧ Returned t (if MainGuard L n v then _ else _) ∧ _
  by_cases hguard : MainGuard L n v
  · have hf : (c.get 29).val≠0 := by change regVal c 29≠0; simp [hc29,hguard]
    obtain ⟨t,k,ht,hk,hret,htb⟩ := CleanRAMMainController.main_runs c r (v+4) hL hguard.2.1
      (by omega) (by omega) hc30 hc26 hc9 hcin
    refine ⟨t,_,Runs.seq ha (Runs.seq hb (Runs.seq hc (Runs.yes hf ht))),?_,?_,htb.trans hcb'⟩
    · have hnL : n≤n*L := by nlinarith
      simp only [show setup.length=3 by rfl,show guardSetup.length=9 by rfl]
      rw [Nat.mul_assoc] at hk ⊢
      rw [Nat.add_mul] at hk ⊢
      omega
    · rw [ite_eq_left hguard]
      exact hret
  · have hf : (c.get 29).val=0 := by change regVal c 29=0; simp [hc29,hguard]
    obtain ⟨t,ht,hret,htb⟩ := fallback_runs c hL hc26
    refine ⟨t,_,Runs.seq ha (Runs.seq hb (Runs.seq hc (Runs.no hf ht))),?_,?_,htb.trans hcb'⟩
    · have hnL : n≤n*L := by nlinarith
      have hLL : L≤n*L := by nlinarith
      simp only [show setup.length=3 by rfl,show guardSetup.length=9 by rfl]
      rw [Nat.mul_assoc]
      have hh : 266100≤6*513*(workK+6)+543*(workK+2)+266100 := by omega
      have hh' := Nat.mul_le_mul_right (n*L) hh
      omega
    · rw [ite_eq_right hguard]; exact hret

#print axioms base_runs
end AssemblyP1.CleanRAMBaseController
