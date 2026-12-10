import AssemblyP1.CleanRAMAdjacencyDegree
import AssemblyP1.CleanRAMReachMarks

/-! Materialize one junction flag from the actual degree words.
Register 25 scans outgoing rows, 26 incoming rows, 19 output flags,
and 27 counts remaining vertices. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphJunctionStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMReachMarks (boolWord)
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
variable {w : ℕ}

structure Ready (s : State w) (out inc dst left : ℕ) : Prop where
  outReg : regVal s 25=out
  incReg : regVal s 26=inc
  destReg : regVal s 19=dst
  countReg : regVal s 27=left

def reads : List Instr := [.load 5 25,.load 6 26]
def compareDegrees : List Arith :=
  [.imm 7 1,.bin .eq 5 5 7,.bin .eq 6 6 7,.bin .mul 5 5 6,.bin .sub 5 7 5]
def advance : List Arith :=
  [.imm 7 5,.bin .add 25 25 7,.bin .add 26 26 7,
   .imm 7 1,.bin .add 19 19 7,.bin .sub 27 27 7]
def body : Code := .seq (block reads)
  (.seq (block (compareDegrees.map Arith.instr))
    (.seq (.prim (.store 19 5)) (block (advance.map Arith.instr))))

def junction (p : ℕ×ℕ) : Bool := decide (p.1≠1 ∨ p.2≠1)

theorem calc_runs (s : State w) (p : ℕ×ℕ)
    (h5 : regVal s 5=p.1) (h6 : regVal s 6=p.2) (hf : 1<2^w) :
    ∃ t,Runs (block (compareDegrees.map Arith.instr)) s t 11 ∧
      regVal t 5=boolWord (junction p) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hsafe : Safe w compareDegrees (regVal s) := by
    by_cases h1 : p.1=1 <;> by_cases h2 : p.2=1 <;>
      simp [compareDegrees,Safe,Arith.result,Arith.update,Arith.dst,natEval,h5,h6,h1,h2,hf]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines compareDegrees s hsafe
  refine ⟨t,ht,?_,hm,hb⟩
  rw [hreg]
  by_cases h1 : p.1=1 <;> by_cases h2 : p.2=1 <;>
    simp [compareDegrees,calculate,Arith.result,Arith.update,Arith.dst,natEval,h5,h6,h1,h2,junction,boolWord]

theorem advance_runs (s : State w) (out inc dst left : ℕ)
    (hr : Ready s out inc dst (left+1)) (ho : out+5<2^w) (hi : inc+5<2^w) (hd : dst+1<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 13 ∧ Ready t (out+5) (inc+5) (dst+1) left ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 27).isLt
    change regVal s 27<2^w at h
    rw [hr.countReg] at h
    omega
  have hsafe : Safe w advance (regVal s) := by
    simp [CleanRAMGraphJunctionStep.advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.outReg,hr.incReg,hr.destReg,hr.countReg,ho,hi,hd,hl,
      show 5<2^w by omega,show 1<2^w by omega]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines advance s hsafe
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hreg] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.outReg,hr.incReg,hr.destReg,hr.countReg]

theorem body_runs (s : State w) (out inc dst left : ℕ) (p : ℕ×ℕ)
    (hr : Ready s out inc dst (left+1))
    (ho : s.mem (encode w out)=encode w p.1)
    (hi : s.mem (encode w inc)=encode w p.2)
    (hval : p.1<2^w ∧ p.2<2^w)
    (hof : out+5<2^w) (hif : inc+5<2^w) (hdf : dst+1<2^w) :
    ∃ t,Runs body s t 33 ∧ Ready t (out+5) (inc+5) (dst+1) left ∧
      t.mem (encode w dst)=encode w (boolWord (junction p)) ∧
      (∀ a,Outside a dst 1 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let u := execBlock reads s
  have hu : Runs (block reads) s u 5 := block_runs _ _
  have hu5 : regVal u 5=p.1 := by
    change (s.mem (s.get 25)).val=_
    rw [get_of_regVal s 25 out hr.outReg (by omega),ho,encode_exact _ _ hval.1]
  have hu6 : regVal u 6=p.2 := by
    change (s.mem (s.get 26)).val=_
    rw [get_of_regVal s 26 inc hr.incReg (by omega),hi,encode_exact _ _ hval.2]
  obtain ⟨v,hv,hv5,hvm,hvb⟩ := calc_runs u p hu5 hu6 (by omega)
  have hvreg (r : Reg) (h : r≠5 ∧ r≠6 ∧ r≠7) : regVal v r=regVal s r := by
    have ha : preserves r (block reads) := by simp [reads,block,preserves,preservesInstr,h.1,h.2.1]
    have hb : preserves r (block (compareDegrees.map Arith.instr)) := by
      simp [compareDegrees,block,preserves,preservesInstr,Arith.instr,h.1,h.2.1,h.2.2]
    exact (congrArg Fin.val (run_frame hv hb)).trans (congrArg Fin.val (run_frame hu ha))
  have hv19 : regVal v 19=dst := (hvreg 19 (by decide)).trans hr.destReg
  let z := (Instr.store 19 5).exec v
  have hzmem : z.mem=Function.update s.mem (encode w dst) (encode w (boolWord (junction p))) := by
    change Function.update v.mem (v.get 19) (v.get 5)=_
    rw [get_of_regVal v 19 dst hv19 (by omega),get_of_regVal v 5 _ hv5 (hv5 ▸ (v.get 5).isLt),hvm]
    rfl
  have hzr : Ready z out inc dst (left+1) :=
    ⟨(hvreg 25 (by decide)).trans hr.outReg,(hvreg 26 (by decide)).trans hr.incReg,hv19,
      (hvreg 27 (by decide)).trans hr.countReg⟩
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs z out inc dst left hzr hof hif hdf
  refine ⟨t,Runs.seq hu (Runs.seq hv (Runs.seq (Runs.prim _ _) ht)),htr,?_,?_,htb.trans hvb⟩
  · rw [htm,hzmem,Function.update_self]
  · intro a ha
    rw [htm,hzmem,Function.update_of_ne]
    intro he
    have hh := congrArg Fin.val he
    rw [encode_exact _ _ (by omega)] at hh
    unfold Outside at ha
    omega

#print axioms body_runs
end AssemblyP1.CleanRAMGraphJunctionStep
