import AssemblyP1.CleanRAMBoothIteration

/-! The fixed RAM loop refines the existing fuel-bounded source loop.
The supplied budget is initialized to 3G by the entry program. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMBoothLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMBoothRead CleanRAMPlacement
open ResearchQuestions
variable {w : ℕ}

def code : Code := .loop 7 CleanRAMBoothIteration.body

theorem source_succ (D : DNAGenome) (fuel : ℕ) (st : CleanMinRotation.State) :
    CleanMinRotation.loop D.sym D.len_pos fuel
      (if CleanMinRotation.done (h:=D.len) st then st else CleanMinRotation.next D.sym D.len_pos st) =
      CleanMinRotation.loop D.sym D.len_pos (fuel+1) st := by
  by_cases hd : CleanMinRotation.done (h:=D.len) st
  · rw [ite_eq_left hd]
    cases fuel <;> simp [CleanMinRotation.loop,hd]
  · simp [CleanMinRotation.loop,hd]

theorem loop_runs (s : State w) (D : DNAGenome) (src fuel : ℕ) (st : CleanMinRotation.State)
    (hr : Ready s src D.len st) (h7 : regVal s 7=fuel)
    (hf : src+D.len<2^w) (hw : 4*D.len+4<2^w) (hm : ReadAt s src D.sym) :
    ∃ t k,Runs code s t k ∧ k≤72*fuel+1 ∧
      Ready t src D.len (CleanMinRotation.loop D.sym D.len_pos fuel st) ∧
      regVal t 7=0 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  induction fuel generalizing s st with
  | zero =>
    exact ⟨s,1,Runs.done h7,by decide,hr,h7,rfl,rfl⟩
  | succ fuel ih =>
    obtain ⟨u,j,hu,hj,hur,hu7,hum,hub⟩ :=
      CleanRAMBoothIteration.body_runs s D src fuel st hr h7 hf hw hm
    obtain ⟨t,k,ht,hk,htr,ht7,htm,htb⟩ :=
      ih u _ hur hu7 (by intro i; rw [hum]; exact hm i)
    have hg : (s.get 7).val≠0 := by change regVal s 7≠0; rw [h7]; omega
    rw [source_succ D fuel st] at htr
    exact ⟨t,1+j+k,Runs.more hg hu ht,by omega,htr,ht7,htm.trans hum,htb.trans hub⟩

theorem preserves_high (r : Reg) (hr : 23≤r.val) : preserves r code :=
  CleanRAMBoothIteration.preserves_high r hr

#print axioms loop_runs
end AssemblyP1.CleanRAMBoothLoop
