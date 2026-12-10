import AssemblyP1.CleanRAMNearCandidateInit

/-! Return from the scoring code to the placement controller, using the
stored header pointer. Do not restore the old winner descriptor: the
new winner stays in registers 24..27. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearCandidateReturn
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMSpill
open CleanRAMNearCandidateInit CleanRAMNearRegion
variable {w : ℕ}

def code : Code := .seq (block (restoreCell 9 31)) (restoreCode 0 controllers)

theorem return_runs (s original : State w) (base L : ℕ)
    (hb : 32≤base) (hf : endAddr base L<2^w)
    (h31 : regVal s 31=spillBase base L)
    (hret : s.mem (encode w (spillBase base L+9))=encode w (header base))
    (hs : Saved original s base) :
    ∃ t,Runs code s t 121 ∧
      (∀ r∈controllers,t.get r=original.get r) ∧
      (∀ r : Reg,r=24 ∨ r=25 ∨ r=26 ∨ r=27 → t.get r=s.get r) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hf' : base+20*L+64<2^w := hf
  obtain ⟨u,hu,hu31,hum,hub,hur⟩ := restore_cell s (spillBase base L) 9 31 h31 (by unfold spillBase; omega)
  have hu31' : regVal u 31=header base := by
    change (u.get 31).val=_
    rw [hu31,hret,encode_exact _ _ (by unfold header; omega)]
  obtain ⟨t,ht,htcells,htm,htb,htr⟩ := restore_runs u (header base) 0 controllers hu31'
    (by simp [controllers,header]; omega) (by decide) (by decide)
  refine ⟨t,Runs.seq hu ht,?_,?_,htm.trans hum,htb.trans hub⟩
  · intro r hr
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
    have hilt : i.val<savedRegs.length := by have hh := i.isLt; change i.val<14 at hh; change i.val<18; omega
    let j : Fin savedRegs.length := ⟨i.val,hilt⟩
    have he : savedRegs.get j=controllers.get i := by
      apply List.getElem_append_left
    have hcell := htcells i
    simp only [Nat.add_zero] at hcell
    rw [←hi,hcell,hum]
    exact (hs j).trans (congrArg (fun q=>original.get q) he)
  · intro r hr
    rcases hr with rfl|rfl|rfl|rfl <;>
      exact (htr _ (by decide) (by decide)).trans (hur _ (by decide) (by decide))

theorem saved_word (s t : State w) (base i : ℕ) (r : Reg)
    (hb : 32≤base) (hi : i<savedRegs.length)
    (hr : savedRegs[i]=r) (hm : Saved s t base) :
    t.mem (encode w (base-(32-i)))=s.get r := by
  have hlen : i<32 := by have h : savedRegs.length=18 := rfl; omega
  have he : base-(32-i)=header base+i := by unfold header; omega
  rw [he,hm ⟨i,hi⟩]
  exact congrArg (fun q=>s.get q) hr

#print axioms return_runs
#print axioms saved_word
end AssemblyP1.CleanRAMNearCandidateReturn
