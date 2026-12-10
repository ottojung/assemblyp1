import AssemblyP1.CleanRAMChainMemory

/-! Test the representative entry at the actual encoded cursor. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMChainRead
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphSuccessor (succWord)
open CleanRAMChainMemory
open CleanObservedGraph
open CleanRAMPlacement (get_of_regVal)
variable {w L K : ℕ}

def setup : List Arith :=
  [.imm 6 1,.bin .sub 6 23 6,.bin .add 5 19 6]
def code : Code := .seq (block (setup.map Arith.instr)) (.prim (.load 7 5))

theorem read_runs (s : State w) (base : ℕ) (a : Array (Arc L K)) (r : Table a)
    (i : Idx a) (h19 : regVal s 19=base) (h23 : regVal s 23=i.val+1)
    (hr : RepAt s base a r) (hf : base+a.size+1<2^w) :
    ∃ t,Runs code s t 9 ∧ regVal t 6=i.val ∧ regVal t 5=base+i.val ∧
      regVal t 7=succWord (r.getD i.val none) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hi := i.isLt
  have hsafe : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h19,h23,
      show 1<2^w by omega,show i.val<2^w by omega,show base+i.val<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines setup s hsafe
  have hu6 : regVal u 6=i.val := by rw [hur]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h23]
  have hu5 : regVal u 5=base+i.val := by rw [hur]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h19,h23]
  let t := (Instr.load 7 5).exec u
  have ht7 : regVal t 7=succWord (r.getD i.val none) := by
    change (u.mem (u.get 5)).val=_
    have hfit := succ_fit a (r.getD i.val none)
    rw [get_of_regVal u 5 (base+i.val) hu5 (by omega),hum,hr i,encode_exact _ _ (by omega)]
  exact ⟨t,Runs.seq hu (Runs.prim _ _),hu6,hu5,ht7,hum,hub⟩

theorem read_preserves (r : Reg) (h : r≠5 ∧ r≠6 ∧ r≠7) : preserves r code := by
  simp [code,setup,block,preserves,preservesInstr,Arith.instr,h.1,h.2.1,h.2.2]

#print axioms read_runs
end AssemblyP1.CleanRAMChainRead
