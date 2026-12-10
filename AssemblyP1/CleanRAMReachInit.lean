import AssemblyP1.CleanRAMReachLoop

/-! Initialize the reachability workspace from the real adjacency
controller registers, and push the first arc's tail. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMReachInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMReachLayout CleanRAMReachStack CleanRAMReachMarks
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
open CleanDenseReachability (init seen_init)
variable {w K E : ℕ}

def layout (arc out inc : ℕ) (K E : ℕ) (ha : arc+7*E≤ out) (ho : out+5*(K+1)≤ inc) : Layout K E :=
  ⟨arc,out,inc,inc+5*(K+1),inc+5*(K+1)+K,ha,ho,le_rfl,rfl⟩

structure Start (s : State w) (arc out inc K E : ℕ) : Prop where
  arcReg : regVal s 16=arc
  outReg : regVal s 24=out
  incReg : regVal s 20=inc
  vertexReg : regVal s 21=K
  edgeReg : regVal s 28=E

def setup : List Arith :=
  [.imm 0 1,.bin .add 17 21 0,.imm 0 5,.bin .mul 17 17 0,
   .bin .add 17 20 17,.bin .add 18 17 21,.imm 0 0,
   .bin .add 1 17 0,.bin .add 2 21 0,.imm 19 0]
def startRead : List Instr := [.imm 5 5,.bin .add 5 16 5,.load 2 5]
def code : Code := .seq (block (setup.map Arith.instr))
  (.seq CleanRAMOutput.fillCode (.seq (block startRead) pushCode))

theorem setup_runs (s : State w) (l : Layout K E)
    (hr : Start s l.arc l.out l.inc K E) (hm : l.marks=l.inc+5*(K+1))
    (hf : l.stack+1<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 21 ∧ Regs t l ∧
      regVal t 1=l.marks ∧ regVal t 2=K ∧ regVal t 19=0 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hs := l.stackEq
  have hsafe : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.vertexReg,hr.incReg,
      show 1<2^w by omega,show 5<2^w by omega,show 0<2^w by omega,
      show K+1<2^w by omega,show (K+1)*5<2^w by omega,
      show l.inc+(K+1)*5<2^w by omega,show l.inc+(K+1)*5+K< 2^w by omega,show K< 2^w by omega]
  obtain ⟨t,ht,hreg,hmem,hbits⟩ := block_refines setup s hsafe
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,hmem,hbits⟩ <;> rw [hreg] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.arcReg,hr.outReg,hr.incReg,hr.vertexReg,hr.edgeReg,hm,hs,Nat.mul_comm]

theorem fill_regs (s t : State w) (l : Layout K E) (k : ℕ)
    (hr : Runs CleanRAMOutput.fillCode s t k) (h : Regs s l) : Regs t l := by
  apply regs_frame s t l h
  intro r hmem
  apply congrArg Fin.val
  apply run_frame hr
  apply CleanSuffixRAMInit.fill_preserves
  all_goals simp at hmem; rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem start_read_runs (s : State w) (arc : ℕ) (start : Fin K)
    (h16 : regVal s 16=arc) (hm : s.mem (encode w (arc+5))=encode w start.val)
    (hf : arc+7<2^w) (hK : K< 2^w) :
    ∃ t,Runs (block startRead) s t 7 ∧ regVal t 2=start.val ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.imm 5 5).exec s
  let v := (Instr.bin .add 5 16 5).exec u
  have hu5 : regVal u 5=5 := encode_exact _ _ (by omega)
  have hu16 : regVal u 16=arc := h16
  have hv5 : regVal v 5=arc+5 := by
    change (CleanRAMArithmetic.add (u.get 16) (u.get 5)).val=_
    rw [add_exact _ _ (by change regVal u 16+regVal u 5<2^w; rw [hu16,hu5]; omega)]
    change regVal u 16+regVal u 5=_
    rw [hu16,hu5]
  let t := (Instr.load 2 5).exec v
  have ht2 : regVal t 2=start.val := by
    change (s.mem (v.get 5)).val=_
    rw [get_of_regVal v 5 (arc+5) hv5 (by omega),hm,encode_exact _ _ (by have := start.isLt; omega)]
  exact ⟨t,block_runs _ _,ht2,rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem init_runs (s : State w) (l : Layout K E) (tail head : Fin E → Fin K)
    (hr : Start s l.arc l.out l.inc K E) (hm : l.marks=l.inc+5*(K+1))
    (hg : FixedAt s l tail head) (hE : 0< E)
    (hf : l.stack+1<2^w) :
    ∃ t,Runs code s t (8*K+47) ∧ Ready t l (init (tail ⟨0,hE⟩)) ∧
      (∀ p,Outside p l.marks (K+1) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  have hs := l.stackEq
  have ha := l.arcSep
  have ho := l.outSep
  have hi := l.incSep
  obtain ⟨u,hu,hur,hu1,hu2,hu19,hum,hub⟩ := setup_runs s l hr hm hf
  let v := execBlock CleanRAMOutput.fillInit u
  obtain ⟨q,hq,hzero,hqf,hqb⟩ := CleanRAMOutput.fill_loop_runs v l.marks K
    (CleanRAMOutput.fill_init u l.marks K (by omega) hu1 hu2) (by omega)
  have hfill : Runs CleanRAMOutput.fillCode u q (8*K+7) := by
    simpa [CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,show 1+5+(8*K+1)=8*K+7 by omega]
      using Runs.seq (block_runs CleanRAMOutput.fillInit u) hq
  have hqr := fill_regs u q l _ hfill hur
  have hq19 : regVal q 19=0 :=
    (congrArg Fin.val (run_frame hfill (CleanSuffixRAMInit.fill_preserves 19 (by decide) (by decide) (by decide) (by decide)))).trans hu19
  let start := tail ⟨0,hE⟩
  have htail : q.mem (encode w (l.arc+5))=encode w start.val := by
    rw [hqf _ (by left; rw [encode_exact _ _ (by omega)]; omega)]
    change u.mem _=_
    rw [hum]
    simpa [start] using hg.tailAt ⟨0,hE⟩
  obtain ⟨z,hz,hz2,hzm,hzb⟩ := start_read_runs q l.arc start hqr.arcReg htail (by omega) (by omega)
  have hreg (r : Reg) (hr' : r≠2 ∧ r≠5) : regVal z r=regVal q r := by
    apply congrArg Fin.val
    apply run_frame hz
    simp [startRead,block,preserves,preservesInstr,hr'.1,hr'.2]
  have hzr : Regs z l := by
    apply regs_frame q z l hqr
    intro r hr'
    apply hreg
    simp at hr'
    rcases hr' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨t,ht,ht19,hts,htf,htb⟩ := push_runs z l.stack [] start hzr.stackReg
    ((hreg 19 (by decide)).trans hq19) hz2 (by intro j hj; simp at hj) (by simpa using hf)
  have htr : Regs t l := by
    apply regs_frame z t l hzr
    intro r hr'
    apply congrArg Fin.val
    apply run_frame ht
    apply push_preserves
    simp at hr'
    rcases hr' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hrun : Runs code s t (8*K+47) := by
    simpa [code,show 1+21+(1+(8*K+7)+(1+7+9))=8*K+47 by omega] using
      Runs.seq hu (Runs.seq hfill (Runs.seq hz ht))
  refine ⟨t,hrun,⟨htr,ht19,?_,hts⟩,?_,htb.trans (hzb.trans (hqb.trans hub))⟩
  · intro x
    rw [seen_init]
    rw [htf _ (by left; rw [encode_exact _ _ (by have := x.isLt; omega)]; have := x.isLt; simp; omega),hzm]
    exact hzero x.val x.isLt
  · intro p hp
    rw [htf _ (by unfold Outside at *; simp; omega),hzm,hqf _ (by unfold Outside at *; omega)]
    exact congrFun hum p

#print axioms init_runs
end AssemblyP1.CleanRAMReachInit
