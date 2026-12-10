import AssemblyP1.CleanRAMNearItemHeader

/-! Reserve one return-pointer cell beyond the score descriptor.
The score writes only the first nine spill words, so the saved header
address remains accessible after evaluation. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearItemFinish
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanRAMNearItemHeader CleanRAMNearItemSetup CleanRAMNearRegion CleanRAMNearPrepare
open CleanRAMNearPrepareSetup
variable {w : ℕ}

def setup : List Arith :=
  [.imm 6 32,.bin .sub 0 31 6,.imm 6 20,.bin .mul 5 7 6,
   .bin .add 31 28 5,.imm 6 9,.bin .add 5 31 6]
def code : Code := .seq (block (setup.map Arith.instr)) (.prim (.store 5 0))

theorem setup_runs (s : State w) (base L G ep K R : ℕ)
    (hr : Arranged s base L G ep K R) (hb : 32≤base)
    (hf : endAddr base L<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 15 ∧
      regVal t 0=base-32 ∧ regVal t 31=spillBase base L ∧
      regVal t 5=spillBase base L+9 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hs' : base+20*L+64<2^w := hf
  have h32 : 32<2^w := by omega
  have h20 : 20<2^w := by omega
  have h9 : 9<2^w := by omega
  have hsub : base-32<2^w := by omega
  have hmul : L*20<2^w := by omega
  have hspill : base+L*20<2^w := by omega
  have had : base+L*20+9<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.base31,hr.baseReg,hr.readLen,
      h32,h20,h9,hsub,hmul,hspill,had]
  obtain ⟨t,ht,hv,hm,hbits⟩ := block_refines setup s hs
  refine ⟨t,ht,?_,?_,?_,hm,hbits⟩ <;> rw [hv] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.base31,hr.baseReg,hr.readLen,spillBase,Nat.mul_comm]

theorem preserves_inputs (r : Reg) (h0 : r≠0) (h5 : r≠5) (h6 : r≠6) (h31 : r≠31) :
    preserves r code := by
  simp [code,setup,block,preserves,preservesInstr,Arith.instr,h0,h5,h6,h31]

theorem finish_runs (s : State w) (base L G ep K R term logs aid n : ℕ) (saved : State w)
    (hr : Loaded s base L G ep K R term logs aid n saved) (hb : 32≤base)
    (hf : endAddr base L<2^w) :
    ∃ t,Runs code s t 17 ∧
      ConfigAt t ⟨L,G,itemBase base L,K,R,repIDBase base L,cellBase base L,base,logs,n,spillBase base L⟩ ∧
      CleanRAMLocalItems.Ready t ep (CleanRAMNearIndexLayout.streamBase base L+(L-1))
        (itemBase base L) G term aid false ∧
      (∀ r : Reg,r=24 ∨ r=25 ∨ r=26 ∨ r=27 → t.get r=saved.get r) ∧
      t.mem (encode w (spillBase base L+9))=encode w (base-32) ∧
      (∀ x,x≠encode w (spillBase base L+9) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hs' : base+20*L+64<2^w := hf
  obtain ⟨u,hu,hu0,hu31,hu5,hum,hub⟩ := setup_runs s base L G ep K R hr.arranged hb hf
  let t := (Instr.store 5 0).exec u
  have ht : Runs code s t 17 := Runs.seq hu (Runs.prim _ _)
  have hmem : t.mem=Function.update s.mem (encode w (spillBase base L+9)) (encode w (base-32)) := by
    change Function.update u.mem (u.get 5) (u.get 0)=_
    rw [hum,get_of_regVal u 5 _ hu5 (by unfold spillBase; omega),
      get_of_regVal u 0 _ hu0 (by omega)]
  have h31 : regVal t 31=spillBase base L := hu31
  have hp (r : Reg) (h0 : r≠0) (h5 : r≠5) (h6 : r≠6) (h31 : r≠31) :
      regVal t r=regVal s r := congrArg Fin.val (run_frame ht (preserves_inputs r h0 h5 h6 h31))
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h31⟩,
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,hub⟩
  · exact (hp 7 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.readLen
  · exact (hp 8 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.height
  · exact (hp 9 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.items
  · exact (hp 19 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.live
  · exact (hp 20 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.reps
  · exact (hp 21 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.repIDs
  · exact (hp 22 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.cells
  · exact (hp 28 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.baseReg
  · exact (hp 29 (by decide) (by decide) (by decide) (by decide)).trans hr.logReg
  · exact (hp 30 (by decide) (by decide) (by decide) (by decide)).trans hr.nReg
  · exact (hp 10 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.idsPtr
  · exact (hp 11 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.statePtr
  · exact (hp 12 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.remaining
  · exact (hp 13 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.dst
  · exact (hp 14 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.one
  · exact (hp 15 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.four
  · exact (hp 16 (by decide) (by decide) (by decide) (by decide)).trans hr.termReg
  · exact (hp 17 (by decide) (by decide) (by decide) (by decide)).trans hr.aidReg
  · exact (hp 18 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.five
  · exact (hp 23 (by decide) (by decide) (by decide) (by decide)).trans hr.arranged.anchor
  · intro r he
    rcases he with rfl|rfl|rfl|rfl <;>
      exact (run_frame ht (preserves_inputs _ (by decide) (by decide) (by decide) (by decide))).trans
        (hr.winnerRegs _ (by simp))
  · rw [hmem,Function.update_self]
  · intro x hx
    rw [hmem,Function.update_of_ne hx]

#print axioms finish_runs
end AssemblyP1.CleanRAMNearItemFinish
