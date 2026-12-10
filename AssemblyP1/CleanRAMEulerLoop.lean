import AssemblyP1.CleanRAMEulerStep

/-! The concrete while loop simulates the fuelled source traversal.
The source measure decreases on every nonempty-stack step. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMEulerState CleanStackEuler
variable {w K E : ℕ}

def code : Code := .loop 12 CleanRAMEulerStep.code

theorem run_nil (g : EGraph K E) (q : EState g) (h : q.vStack=[]) (fuel : ℕ) :
    run g q fuel=q := by
  induction fuel with
  | zero => rfl
  | succ f ih => rw [run_succ,step_of_nil g q h,ih]

set_option maxHeartbeats 1600000 in
theorem loop_runs (g : EGraph K E) (l : Layout K E (total g)) (fuel : ℕ)
    (s : State w) (q : EState g) (hs : StateAt s l g q) (hfixed : FixedAt s l g)
    (hc : Conserved g q) (hrel : StackRel g q) (hm : meas g q≤fuel)
    (hdeg : ∀ v,(g.adj v).length≤4) (hf : Fits l w)
    (hK : K<2^w) (hE : E<2^w) :
    ∃ t k,Runs code s t k ∧ k≤197*fuel+1 ∧
      StateAt t l g (run g q fuel) ∧ FixedAt t l g ∧
      Frame l s t ∧ t.bits=s.bits := by
  induction fuel generalizing s q with
  | zero =>
    have hz : q.vStack=[] := by
      apply List.length_eq_zero_iff.mp
      unfold meas at hm
      omega
    have hr : regVal s 12=0 := by simp [hs.vCount,hz]
    refine ⟨s,1,?_,by omega,?_,hfixed,fun _ _=>rfl,rfl⟩
    · exact Runs.done hr
    · exact hs
  | succ f ih =>
    by_cases hz : q.vStack=[]
    · have hr : regVal s 12=0 := by simp [hs.vCount,hz]
      refine ⟨s,1,Runs.done hr,by omega,?_,hfixed,fun _ _=>rfl,rfl⟩
      rw [run_nil g q hz]
      exact hs
    · obtain ⟨u,j,hu,hj,hus,huf,hframe,hub⟩ :=
        CleanRAMEulerStep.step_runs g s l q hz hs hfixed hc hrel hdeg hf hK hE
      have hdec := meas_step g q hz
      obtain ⟨t,k,ht,hk,hts,htf,htframe,htb⟩ :=
        ih u (step g q) hus huf (step_conserved g q hc) (step_stackRel g q hrel) (by omega)
      have hnz : (s.get 12).val≠0 := by
        change regVal s 12≠0
        rw [hs.vCount]
        exact fun hh=>hz (List.length_eq_zero_iff.mp hh)
      refine ⟨t,1+j+k,Runs.more hnz hu ht,by omega,?_,htf,frame_trans hframe htframe,htb.trans hub⟩
      rw [run_succ]
      exact hts

theorem loop_preserves31 : preserves 31 code := CleanRAMEulerStep.step_preserves31

#print axioms loop_runs
end AssemblyP1.CleanRAMEulerLoop
