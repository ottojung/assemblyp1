import AssemblyP1.CleanRAMBaseController
import AssemblyP1.CleanRAMShortcut

/-! A single fixed operational word-RAM program for the concrete clean
estimator. Shortcut success never consumes confidence bits. On failure
the capped decoder and exact guarded main branch execute. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMComplete
open ResearchQuestions CleanExplicitOutput CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMReturn CleanRAMShortcut CleanRAMBaseController CleanFullEstimator CleanBinaryInput
open CleanLinearRuntime CleanGuardSuccess CleanRAMPlacement
variable {n L : ℕ}

def nonempty : Code := .seq CleanRAMShortcut.code
  (.branch 27 (.prim (.mov 27 26)) CleanRAMBaseController.code)
def code : Code := .branch 30 nonempty CleanRAMBaseController.fallbackCode

open scoped Classical in
theorem complete_pos (r : Input n L) (bs : List Bool) (hn : 0<n) (hL : 0<L) :
    completeBits mainRule L n bs (readAt r)=
      if allRot r hn hL then CleanFullLength.readGenome hL (readAt r ⟨0,hn⟩)
      else baseBits mainRule L n bs (readAt r) := by
  have aux (m : ℕ) (hm : 1+m=n) :
      CleanACRotation.compose hL m (baseBits mainRule L (1+m) bs) (resize hm (readAt r)) =
        if allRot r hn hL then CleanFullLength.readGenome hL (readAt r ⟨0,hn⟩)
        else baseBits mainRule L n bs (readAt r) := by
    subst n
    have hresize : resize (rfl : 1+m=1+m) (readAt r)=readAt r := by
      funext i; rfl
    rw [hresize]
    unfold CleanACRotation.compose
    dsimp only
    have hrot : CleanACRotation.allRotate hL (readAt r (Fin.castAdd m 0))
        (fun i : Fin m=>readAt r (Fin.natAdd 1 i))=true ↔ allRot r hn hL := by
      rw [CleanACRotation.allRotate_iff]
      unfold allRot
      constructor
      · intro h i
        let j : Fin m := ⟨i.val,by have hi:=i.isLt; omega⟩
        have hh := h j
        have h1 : Fin.natAdd 1 j=(⟨i.val+1,by have hi:=i.isLt; omega⟩ : Fin (1+m)) := by apply Fin.ext; simp [j,Fin.natAdd]; omega
        have h0 : Fin.castAdd m (0 : Fin 1)=(⟨0,hn⟩ : Fin (1+m)) := by apply Fin.ext; rfl
        rw [h1,h0] at hh
        exact hh
      · intro h i
        let j : Fin (1+m-1) := ⟨i.val,by have hi:=i.isLt; omega⟩
        have hh := h j
        have h1 : Fin.natAdd 1 i=(⟨j.val+1,by have hj:=j.isLt; omega⟩ : Fin (1+m)) := by apply Fin.ext; simp [j,Fin.natAdd]; omega
        have h0 : Fin.castAdd m (0 : Fin 1)=(⟨0,hn⟩ : Fin (1+m)) := by apply Fin.ext; rfl
        rw [h1,h0]
        exact hh
    by_cases h : allRot r hn hL
    · rw [ite_eq_left (hrot.mpr h),ite_eq_left h]
      rfl
    · rw [ite_eq_right (fun hh=>h (hrot.mp hh)),ite_eq_right h]
  unfold completeBits
  rw [dite_eq_left hL,dite_eq_left hn]
  exact aux (n-1) (by omega)

open scoped Classical in
set_option maxHeartbeats 1500000 in
theorem complete_runs (s : State (width n L)) (r : Input n L) (hL : 2≤L)
    (h30 : regVal s 30=n) (h26 : regVal s 26=L) (hin : CleanRAMInput.InputRegion s 0 r)
    (hbs : s.bits=[] ∨ ∃ bs,s.bits=true::bs) :
    ∃ t k,Runs code s t k ∧
      k≤(6*513*(workK+6)+543*(workK+2)+266400)*(n*L+L)+2800 ∧
      Returned t (completeBits mainRule L n s.bits (readAt r)) := by
  by_cases hn : 0<n
  · have hg : (s.get 30).val≠0 := by change regVal s 30≠0; omega
    obtain ⟨a,j,ha,hj,hflag,ha30,ha26,ham,hab⟩ := shortcut_runs s r hn hL h30 h26 hin
    rw [complete_pos r s.bits hn (by omega)]
    have hcoef : 280≤6*513*(workK+6)+543*(workK+2)+266400 := by omega
    by_cases h : allRot r hn (by omega : 0<L)
    · have hf : (a.get 27).val≠0 := by change regVal a 27≠0; simp [hflag,h]
      let t := (Instr.mov 27 26).exec a
      have ht : Returned t (CleanFullLength.readGenome (by omega : 0<L) (readAt r ⟨0,hn⟩)) := by
        refine ⟨ha26,?_⟩
        apply CleanRAMOutput.array_output
        intro i
        change a.mem (encode _ (0+i.val))=encode _ ((readAt r ⟨0,hn⟩) i).val
        rw [ham]
        have hr := CleanRAMInput.region_read s 0 r hin ⟨0,hn⟩ i
        simpa using hr
      refine ⟨t,1+(1+j+(1+1)),Runs.yes hg (Runs.seq ha (Runs.yes hf (Runs.prim _ _))),?_,?_⟩
      · have hh := Nat.mul_le_mul_right (n*L+L) hcoef
        rw [Nat.mul_assoc] at hj
        omega
      · rw [ite_eq_left h]
        exact ht
    · have hf : (a.get 27).val=0 := by change regVal a 27=0; simp [hflag,h]
      have hi : CleanRAMInput.InputRegion a 0 r := by intro i q; rw [ham]; exact hin i q
      obtain ⟨t,k,ht,hk,hret,htb⟩ := base_runs a r hL hn ha30 ha26 hi (by rw [hab]; exact hbs)
      refine ⟨t,1+(1+j+(1+k)),Runs.yes hg (Runs.seq ha (Runs.no hf ht)),?_,?_⟩
      · rw [Nat.mul_assoc] at hj hk
        rw [Nat.add_mul] at hk
        rw [Nat.mul_add,Nat.add_mul]
        omega
      · rw [ite_eq_right h,←hab]
        exact hret
  · have he : n=0 := by omega
    have hg : (s.get 30).val=0 := by change regVal s 30=0; omega
    obtain ⟨t,ht,hret,htb⟩ := CleanRAMBaseController.fallback_runs s hL h26
    refine ⟨t,1+(8*L+15),Runs.no hg ht,?_,?_⟩
    · have hc : 8≤6*513*(workK+6)+543*(workK+2)+266400 := by omega
      have hh := Nat.mul_le_mul_right (n*L+L) hc
      omega
    · simp [completeBits,show 0<L by omega,hn]
      exact hret

#print axioms complete_runs
end AssemblyP1.CleanRAMComplete
