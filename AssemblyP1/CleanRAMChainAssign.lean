import AssemblyP1.CleanRAMChainFoldLoop

/-! Initialize the actual representative array and perform the full
source assignment pass. The number of fresh writes is bounded by E. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMChainAssign
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMChainMemory CleanRAMChainSeed
open CleanGraphAssignmentCost (assignReps_eq_foldl assignReps_writes_le)
open CleanObservedGraph CleanArrayPropagation
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def setup : List Arith :=
  [.bin .add 18 17 21,.imm 0 0,.bin .add 1 19 0,.bin .add 2 28 0,
   .bin .add 14 18 0,.imm 25 1,.bin .add 27 28 0]
def initCode : Code := .seq (block (setup.map Arith.instr)) CleanRAMOutput.fillCode
def code : Code := .seq initCode CleanRAMChainFoldLoop.code

theorem init_runs (s : State w) (base dst : ℕ) (a : Array (Arc L K))
    (h17 : regVal s 17+regVal s 21=base)
    (h19 : regVal s 19=dst) (h28 : regVal s 28=a.size)
    (hsep : base+2*a.size≤ dst) (hf : dst+a.size+1<2^w) :
    ∃ t,Runs initCode s t (8*a.size+23) ∧ Ready t base dst 0 a.size a ∧
      RepAt t dst a (Array.replicate a.size none) ∧
      (∀ p,Outside p dst a.size → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  have hsafe : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h17,h19,h28,
      show base<2^w by omega,show 0<2^w by omega,show 1<2^w by omega,
      show dst<2^w by omega,show a.size<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines setup s hsafe
  have hvals : Ready u base dst 0 a.size a ∧ regVal u 1=dst ∧ regVal u 2=a.size := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> rw [hur] <;>
      simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h17,h19,h28]
  obtain ⟨hur',hu1,hu2⟩ := hvals
  let v := execBlock CleanRAMOutput.fillInit u
  obtain ⟨t,ht,hzero,htf,htb⟩ := CleanRAMOutput.fill_loop_runs v dst a.size
    (CleanRAMOutput.fill_init u dst a.size (by omega) hu1 hu2) (by omega)
  have hfill : Runs CleanRAMOutput.fillCode u t (8*a.size+7) := by
    simpa [CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,show 1+5+(8*a.size+1)=8*a.size+7 by omega]
      using Runs.seq (block_runs CleanRAMOutput.fillInit u) ht
  have hreg (r : Reg) (hr : r∈[(18 : Reg),19,14,25,27,28]) : regVal t r=regVal u r := by
    apply congrArg Fin.val
    apply run_frame hfill
    apply CleanSuffixRAMInit.fill_preserves
    all_goals simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hrun : Runs initCode s t (8*a.size+23) := by
    simpa [initCode,setup,show 1+15+(8*a.size+7)=8*a.size+23 by omega] using Runs.seq hu hfill
  exact ⟨t,hrun,⟨(hreg 18 (by decide)).trans hur'.baseReg,(hreg 19 (by decide)).trans hur'.destReg,
    (hreg 14 (by decide)).trans hur'.ptrReg,(hreg 25 (by decide)).trans hur'.idReg,
    (hreg 27 (by decide)).trans hur'.countReg,(hreg 28 (by decide)).trans hur'.edgeReg⟩,
    rep_zero t dst a hzero,fun p hp=>(htf p hp).trans (congrFun hum p),htb.trans hub⟩

theorem assign_runs (s : State w) (base dst : ℕ) (a : Array (Arc L K))
    (succ : Table a) (seed : Array Bool)
    (h17 : regVal s 17+regVal s 21=base)
    (h19 : regVal s 19=dst) (h28 : regVal s 28=a.size)
    (hS : SuccAt s base a succ) (hB : SeedAt s base a seed)
    (hsep : base+2*a.size≤ dst) (hf : dst+a.size+1<2^w) :
    ∃ t k,Runs code s t k ∧ k≤77*a.size+25 ∧
      Ready t base dst a.size 0 a ∧ RepAt t dst a (assignReps a succ seed).1 ∧
      (∀ p,Outside p dst a.size → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hum,huf,hub⟩ := init_runs s base dst a h17 h19 h28 hsep hf
  have hus := succ_before s u base dst a.size a succ hS hsep (by omega) huf
  have hub' := seed_before s u base dst a.size a seed hB hsep (by omega) huf
  obtain ⟨t,k,ht,hk,htr,htm,htmono,htsize,htf,htb⟩ :=
    CleanRAMChainFoldLoop.fold_runs u base dst 0 a succ seed (List.finRange a.size)
      (Array.replicate a.size none,0) (by simpa using hur) hum hus hub' (by simp)
      (CleanRAMAdjacencySource.seq_finRange _) hsep hf
  rw [←assignReps_eq_foldl] at hk htm
  have hw := assignReps_writes_le a succ seed
  simp only [Nat.sub_zero,List.length_finRange] at hk
  exact ⟨t,1+(8*a.size+23)+k,Runs.seq hu ht,by omega,by simpa using htr,htm,
    fun p hp=>(htf p hp).trans (huf p hp),htb.trans hub⟩

theorem assign_preserves (r : Reg) (hr : r∈[(16 : Reg),17,19,20,21,24,28,29,30,31]) :
    preserves r code := by
  have hfill : preserves r CleanRAMOutput.fillCode := by
    apply CleanSuffixRAMInit.fill_preserves
    all_goals simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨⟨?_,hfill⟩,?_⟩
  · simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [setup,block,preserves,preservesInstr,Arith.instr]
  · apply CleanRAMChainFoldLoop.fold_preserves
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

#print axioms assign_runs
end AssemblyP1.CleanRAMChainAssign
