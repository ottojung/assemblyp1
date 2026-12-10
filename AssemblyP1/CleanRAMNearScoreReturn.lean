import AssemblyP1.CleanRAMNearCallFrame

/-! Join score and return without re-elaborating the source estimator.
The return pointer at spill+9 is outside every score-write region. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearScoreReturn
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMNearCandidateInit CleanRAMNearCandidateReturn CleanRAMNearCallFrame
open CleanRAMNearCandidatePrep CleanRAMNearCandidateData CleanRAMNearIndexLayout
open CleanRAMNearPrepare CleanRAMNearRegion CleanRAMNearWinner
open CleanRAMNearPreparedCandidate
open CleanRAMCopy (Outside)
open ResearchQuestions
variable {w : ℕ}

theorem prep_before (s v : State w) (base L p : ℕ)
    (hb : 32≤base) (hL : 2≤L) (hf : workEnd base L<2^w)
    (hp : Frame s v base L)
    (hpos : p< header base ∨ base≤p ∧ p< base+4*L) :
    v.mem (encode w p)=s.mem (encode w p) := by
  obtain ⟨hrep,_,_,hend⟩ := range_values base L
  have hh : header base=base-32 := rfl
  have hs : spillBase base L=base+20*L := rfl
  have hpf : p<2^w := by omega
  have hret : spillBase base L+9<2^w := by omega
  apply hp
  · unfold Outside
    rw [encode_exact _ _ hpf]
    omega
  · unfold Outside
    rw [encode_exact _ _ hpf]
    omega
  · intro he
    have hv := congrArg Fin.val he
    rw [encode_exact _ _ hpf,encode_exact _ _ hret] at hv
    omega

theorem return_frame_runs (s v q : State w) (base L G K R : ℕ)
    (a : Option (DNAGenome×ℤ))
    (hb : 32≤base) (hL : 2≤L) (hf : workEnd base L<2^w)
    (hG : G≤2*L) (hK : K≤5*L) (hR : R≤2*L)
    (hp : Frame s v base L) (hs : Saved s v base)
    (hret : v.mem (encode w (spillBase base L+9))=encode w (header base))
    (h31 : regVal q 31=spillBase base L)
    (hw : WinnerAt q (winnerBase base L) a)
    (hscore : ∀ x,Outside x (itemBase base L) (5*G) →
      Outside x (cellBase base L) (5*K) →
      Outside x (pairsBase base L) (2*K) →
      Outside x (repsBase base L) (2*R) →
      Outside x (spillBase base L) 9 →
      Outside x (winnerBase base L) (2*L) → q.mem x=v.mem x) :
    ∃ u,Runs CleanRAMNearCandidateReturn.code q u 121 ∧
      WinnerAt u (winnerBase base L) a ∧
      (∀ r∈controllers,u.get r=s.get r) ∧ CallFrame s u base L ∧ u.bits=q.bits := by
  obtain ⟨hrep,hidx,hstream,hend⟩ := range_values base L
  have hhead : header base=base-32 := rfl
  have hsp : spillBase base L=base+20*L := rfl
  have hwin : winnerBase base L=base+2*L := rfl
  have hprep : prepEnd base L=indexBase base L := rfl
  have hframe := score_frame v q base L G K R hG hK hR hscore
  have hsave : Saved s q base := by
    intro i
    have hi := i.isLt
    change i.val<18 at hi
    rw [hframe _ (by unfold Outside; left; rw [encode_exact _ _ (by omega)]; omega)]
    exact hs i
  have hrAddr : spillBase base L+9<2^w := by omega
  have hret' : q.mem (encode w (spillBase base L+9))=encode w (header base) := by
    rw [hscore]
    · exact hret
    all_goals unfold Outside
    all_goals rw [encode_exact _ _ hrAddr]
    all_goals simp only [spillBase,itemBase,cellBase,endAddr,pairsBase,repsBase,winnerBase]
    all_goals omega
  obtain ⟨u,hu,hur,huw,hum,hub⟩ :=
    return_runs q s base L hb (by unfold endAddr; omega) h31 hret' hsave
  refine ⟨u,hu,?_,hur,combine s v q u base L hb hL hf hp hframe hum,hub⟩
  refine ⟨?_,?_⟩
  · exact (CleanRAMSelection.candidate_frame q u 26 25 24 27
      (congrArg Fin.val (huw 26 (by simp))) (congrArg Fin.val (huw 25 (by simp)))
      (congrArg Fin.val (huw 24 (by simp))) (congrArg Fin.val (huw 27 (by simp)))).trans hw.1
  · intro E z he i
    rw [hum]
    exact hw.2 E z he i

#print axioms return_frame_runs
end AssemblyP1.CleanRAMNearScoreReturn
