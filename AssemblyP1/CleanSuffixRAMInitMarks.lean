import AssemblyP1.CleanSuffixRAMRows

/-! Initialize the non-root lengths after zero-filling the suffix store.
One stride-eight store per row; all other words are preserved. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMInitMarks
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMPlacement
open CleanSuffixRAMRows
def advance : List Arith := [.bin .add 5 5 6,.bin .sub 26 26 16]
def body : Code := .seq (.prim (.store 5 16)) (block (advance.map Arith.instr))
def code : Code := .loop 26 body
structure Ready {w : ℕ} (s : State w) (ptr left : ℕ) : Prop where
  pointer : regVal s 5=ptr
  count : regVal s 26=left
  one : regVal s 16=1
  stride : regVal s 6=8

theorem body_runs {w : ℕ} (s : State w) (ptr left : ℕ) (hr : Ready s ptr (left+1)) (hf : ptr+8<2^w) :
    ∃ t,Runs body s t 7 ∧ Ready t (ptr+8) left ∧ t.mem (encode w ptr)=encode w 1 ∧
      (∀ x,x≠encode w ptr → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hum,huf,hub,hur⟩ := store_runs s ptr 16 (encode w 1) (by omega) hr.pointer
    (get_of_regVal s 16 1 hr.one (by omega))
  have hv (r : Reg) : regVal u r=regVal s r := congrArg Fin.val (hur r)
  have hp := (hv 5).trans hr.pointer
  have hl := (hv 26).trans hr.count
  have h1 := (hv 16).trans hr.one
  have h8 := (hv 6).trans hr.stride
  have hleft : left<2^w := by have h := (s.get 26).isLt; change regVal s 26<2^w at h; rw [hr.count] at h; omega
  have hs : Safe w advance (regVal u) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hp,hl,h1,h8,hf,hleft]
  obtain ⟨t,ht,htv,htm,htb⟩ := block_refines advance u hs
  refine ⟨t,Runs.seq hu ht,⟨?_,?_,?_,?_⟩,by rw [htm,hum],fun x hx=>by rw [htm,huf x hx],htb.trans hub⟩ <;> rw [htv] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hp,hl,h1,h8]

theorem loop_runs {w : ℕ} (s : State w) (ptr left : ℕ) (hr : Ready s ptr left)
    (hf : ptr+8*left<2^w) :
    ∃ t,Runs code s t (8*left+1) ∧ Ready t (ptr+8*left) 0 ∧
      (∀ i<left,t.mem (encode w (ptr+8*i))=encode w 1) ∧
      (∀ x,(∀ i<left,x≠encode w (ptr+8*i)) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  induction left generalizing s ptr with
  | zero =>
    exact ⟨s,Runs.done hr.count,by simpa using hr,fun i hi=>by omega,fun _ _=>rfl,rfl⟩
  | succ left ih =>
    have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.count]; omega
    obtain ⟨u,hu,hur,hum,huf,hub⟩ := body_runs s ptr left hr (by omega)
    obtain ⟨t,ht,htr,htm,htf,htb⟩ := ih u (ptr+8) hur (by omega)
    have hrun : Runs code s t (1+7+(8*left+1)) := Runs.more hg hu ht
    refine ⟨t,by convert hrun using 1; omega,?_,?_,?_,htb.trans hub⟩
    · convert htr using 1; omega
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero]
        rw [htf,hum]
        intro j hj he
        have hh := congrArg Fin.val he
        rw [encode_exact _ _ (by omega),encode_exact _ _ (by omega)] at hh
        omega
      | succ i =>
        have he : ptr+8*(i+1)=ptr+8+8*i := by omega
        rw [he]
        exact htm i (by omega)
    · intro x hx
      rw [htf,huf _ (by simpa using hx 0 (by omega))]
      intro i hi
      have he : ptr+8+8*i=ptr+8*(i+1) := by omega
      rw [he]
      exact hx (i+1) (by omega)

#print axioms loop_runs
end AssemblyP1.CleanSuffixRAMInitMarks
