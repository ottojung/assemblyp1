import AssemblyP1.CleanRAMReachCheckLoop

/-! Initialize and run the final read-only endpoint scan. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMReachCheck
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMReachMarks CleanRAMReachLayout CleanRAMReachCheckLoop
open CleanRAMReachNeighborRead
open CleanDenseReachability (seen)
variable {w K E : ℕ}

def setup : List Instr := [.mov 27 16,.mov 26 28,.imm 29 1]
def code : Code := .seq (block setup) CleanRAMReachCheckLoop.code

theorem scan_preserves (r : Reg) (hr : r∈[(16 : Reg),17,18,19,20,21,24,28]) :
    preserves r code := by
  have h1 (off : ℕ) : preserves r (CleanRAMReachCheckEnd.code off) := by
    apply CleanRAMReachCheckEnd.check_preserves
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨?_,?_⟩
  · simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [setup,block,preserves,preservesInstr]
  · change preserves r (CleanRAMReachCheckEnd.code 5) ∧
      preserves r (CleanRAMReachCheckEnd.code 6) ∧
      preserves r (block (CleanRAMReachCheckLoop.advance.map CleanRAMNumeric.Arith.instr))
    refine ⟨h1 5,h1 6,?_⟩
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [CleanRAMReachCheckLoop.advance,block,preserves,preservesInstr,CleanRAMNumeric.Arith.instr]

theorem check_runs (s : State w) (l : Layout K E) (tail head : Fin E → Fin K)
    (st : CleanDenseReachability.State K)
    (hr : Regs s l) (hg : FixedAt s l tail head)
    (hm : MarksAt s l.marks st) (hf : l.stack+1<2^w) :
    ∃ t k,Runs code s t k ∧ k≤42*E+9 ∧
      regVal t 29=boolWord ((List.finRange E).all fun e=>seen st (tail e) && seen st (head e)) ∧
      Regs t l ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hls := l.stackEq
  have ha := l.arcSep
  have ho := l.outSep
  have hi := l.incSep
  let u := execBlock setup s
  have hu : Runs (block setup) s u 7 := block_runs _ _
  have hur : CleanRAMReachCheckLoop.Ready u l.marks l.arc E true :=
    ⟨hr.markReg,hr.arcReg,hr.edgeReg,encode_exact _ _ (by omega)⟩
  let ps := (List.finRange E).map fun e=>(tail e,head e)
  have hp : PairsAt u l.arc ps := pairs_of_ends u l.arc tail head hg.tailAt hg.headAt
  obtain ⟨t,k,ht,hk,htr,htm,htb⟩ :=
    CleanRAMReachCheckLoop.loop_runs u l.marks l.arc ps st true
      (by simpa [ps] using hur) hm hp (by simp [ps]; omega) (by omega)
  have hrun : Runs code s t (1+7+k) := Runs.seq hu ht
  have hregs : Regs t l := by
    apply regs_frame s t l hr
    intro r hh
    exact congrArg Fin.val (run_frame hrun (scan_preserves r (by simp at hh ⊢; tauto)))
  refine ⟨t,1+7+k,hrun,?_,?_,hregs,htm,htb⟩
  · simp [ps] at hk
    omega
  · simpa [ps,good,Function.comp_def] using htr.flag

#print axioms check_runs
end AssemblyP1.CleanRAMReachCheck
