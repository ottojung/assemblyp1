import AssemblyP1.CleanRAMChainSeed

/-! Advance the actual ascending seed scan after the optional chain.
The source update counter is proof-only and bounds the running time. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMChainFoldStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMChainMemory CleanRAMChainSeed
open CleanObservedGraph
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def advance : List Arith :=
  [.imm 6 1,.bin .add 25 25 6,.bin .sub 27 27 6,.imm 6 2,.bin .add 14 14 6]
def body : Code := .seq CleanRAMChainSeed.code (block (advance.map Arith.instr))

theorem advance_runs (s : State w) (base dst i left : ℕ) (a : Array (Arc L K))
    (hr : Ready s base dst i (left+1) a) (hi : i< a.size) (hsep : base+2*a.size≤ dst)
    (hf : dst+a.size+1<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 11 ∧
      Ready t base dst (i+1) left a ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 27).isLt
    change regVal s 27<2^w at h
    rw [hr.countReg] at h
    omega
  have hsafe : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.idReg,hr.countReg,hr.ptrReg,hl,
      show 1<2^w by omega,show i+1+1<2^w by omega,show 2<2^w by omega,
      show base+2*i+2<2^w by omega]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines advance s hsafe
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hreg] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.baseReg,hr.destReg,hr.ptrReg,hr.idReg,hr.countReg,hr.edgeReg,Nat.mul_succ,Nat.add_assoc]

theorem body_runs (s : State w) (base dst left : ℕ) (a : Array (Arc L K))
    (succ r : Table a) (seed : Array Bool) (i : Idx a) (cnt : ℕ)
    (hr : Ready s base dst i.val (left+1) a)
    (hm : RepAt s dst a r) (hs : SuccAt s base a succ) (hb : SeedAt s base a seed)
    (hsize : r.size=a.size) (hsep : base+2*a.size≤ dst) (hf : dst+a.size+1<2^w) :
    let res := CleanGraphAssignmentCost.assignStep a succ seed (r,cnt) i
    ∃ t k,Runs body s t k ∧ k≤30*(res.2-cnt)+38 ∧
      Ready t base dst (i.val+1) left a ∧ RepAt t dst a res.1 ∧
      cnt≤ res.2 ∧ res.1.size=a.size ∧
      (∀ p,Outside p dst a.size → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  obtain ⟨u,j,hu,hj,hur,hum,hmono,husize,huf,hub⟩ :=
    seed_runs s base dst (left+1) a succ r seed i cnt hr hm hs hb hsize hsep hf
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs u base dst i.val left a hur i.isLt hsep hf
  exact ⟨t,1+j+11,Runs.seq hu ht,by omega,htr,
    fun i=>by rw [htm]; exact hum i,hmono,husize,fun p hp=>by rw [htm,huf p hp],htb.trans hub⟩

theorem body_preserves (r : Reg)
    (h : r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠8 ∧ r≠13 ∧ r≠14 ∧ r≠22 ∧ r≠23 ∧ r≠25 ∧ r≠26 ∧ r≠27) :
    preserves r body := by
  refine ⟨CleanRAMChainSeed.code_preserves r
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
      h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1⟩,?_⟩
  simp [advance,block,preserves,preservesInstr,Arith.instr,h.2.1,h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2]

#print axioms body_runs
end AssemblyP1.CleanRAMChainFoldStep
