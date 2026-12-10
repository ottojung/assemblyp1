import AssemblyP1.CleanRAMFinalDriver

/-! End-to-end execution of the guarded main estimator on the original
explicit reads, including graph rejection, both score scans and final
materialization. The outer shortcut and confidence decoder are separate. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMMainController
open ResearchQuestions CleanExplicitOutput CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMMainPrepared CleanRAMMainNear CleanRAMMainSource CleanRAMReturn
open CleanConcreteComposition CleanRealizableGuard CleanWeightedRealizer CleanLinearRuntime CleanGuardSuccess
variable {n L : ℕ}

def code : Code := .seq CleanRAMMainPrepared.code (.seq CleanRAMMainNear.code CleanRAMFinalDriver.code)

theorem main_runs (s : State (width n L)) (r : Input n L)
    (confidence : ℕ) (hL : 2≤L) (hn : 64*L≤n) (hc : 0<confidence) (hc' : confidence≤n+5)
    (h30 : regVal s 30=n) (h26 : regVal s 26=L) (h9 : regVal s 9=confidence)
    (hin : CleanRAMInput.InputRegion s 0 r) :
    ∃ t k,Runs code s t k ∧
      k≤(6*513*(workK+6)+543*(workK+2)+266000)*n*L+2600 ∧
      Returned t (CleanMainComposition.main (CleanNearIndex.indexer minStart) (guarded graphPrep) realize L n confidence
        (first r) (second r) (third r)) ∧ t.bits=s.bits := by
  obtain ⟨a,alloc,out,S,j,old,ha,hj,hp,hab⟩ :=
    prepared_runs s r confidence hL hn hc hc' h30 h26 h9 hin
  obtain ⟨b,k,anchor,hb,hk,hanchor,hw,hlen,hf⟩ :=
    near_runs a r confidence alloc out S old hp hL hn hc'
  obtain ⟨t,c,ht,htc,hret,htb⟩ :=
    CleanRAMFinalDriver.final_runs a b r confidence alloc out S old hp hf hL hn _ hw hlen
  refine ⟨t,1+j+(1+k+c),Runs.seq ha (Runs.seq hb ht),?_,?_,htb.trans (hf.2.trans hab)⟩
  · have hnn : n≤n*L := by nlinarith
    rw [Nat.mul_assoc]
    rw [Nat.mul_assoc] at hj hk
    rw [Nat.add_mul] at hj ⊢
    omega
  · rw [main_eq_source r confidence anchor (by omega) hanchor]
    have he : old.value=largeResult r confidence := hp.oldValue
    rw [←he]
    exact hret

#print axioms main_runs
end AssemblyP1.CleanRAMMainController
