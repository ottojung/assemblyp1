import AssemblyP1.CleanRAMPayloadLoop

/-! Compute the next free address from the actual representative
array end, initialize exactly two words per present-ID capacity,
and prepare the ascending payload scan. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMPayloadInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMPayloadBody (Ready)
open CleanRAMPayloadScatter (Payload CellsAt empty_cells)
open CleanRAMCopy (Outside)
variable {w : ℕ}

def setup : List Arith :=
  [.bin .add 14 19 28,.imm 7 0,.bin .add 1 14 7,.imm 7 2,
   .bin .mul 2 27 7,.imm 25 0,.imm 7 0,.bin .add 26 28 7]
def code : Code := .seq (block (setup.map Arith.instr)) CleanRAMOutput.fillCode

theorem setup_preserves (r : Reg) (h : r∉[(1 : Reg),2,7,14,25,26]) :
    preserves r (block (setup.map Arith.instr)) := by
  simp only [List.mem_cons,not_or] at h
  simp [setup,block,preserves,preservesInstr,Arith.instr,
    h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]

theorem init_preserves (r : Reg) (h : r∉[(1 : Reg),2,3,4,7,14,25,26]) :
    preserves r code := by
  simp only [List.mem_cons,not_or] at h
  refine ⟨setup_preserves r ?_,CleanSuffixRAMInit.fill_preserves r h.1 h.2.1 h.2.2.1 h.2.2.2.1⟩
  simp only [List.mem_cons,not_or]
  tauto

theorem init_runs (s : State w) (arc dst E cap : ℕ)
    (h16 : regVal s 16=arc) (h19 : regVal s 19=dst)
    (h28 : regVal s 28=E) (h27 : regVal s 27=cap)
    (hw : 2<2^w) (hf : dst+E+2*cap+1<2^w) :
    let payload := dst+E
    ∃ t,Runs code s t (16*cap+25) ∧ Ready t arc payload 0 E ∧
      CellsAt t payload (Array.replicate cap none) ∧
      (∀ p,Outside p payload (2*cap) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  have hsafe : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h19,h28,h27,
      show dst+E<2^w by omega,show 0<2^w by omega,hw,
      show cap*2<2^w by omega,show E<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines setup s hsafe
  have huR : Ready u arc (dst+E) 0 E := by
    constructor <;> rw [hur] <;>
      simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h19,h28,h27]
  have hu1 : regVal u 1=dst+E := by
    rw [hur]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h19,h28]
  have hu2 : regVal u 2=2*cap := by
    rw [hur]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h27,Nat.mul_comm]
  let v := execBlock CleanRAMOutput.fillInit u
  obtain ⟨t,ht,hzero,htf,htb⟩ := CleanRAMOutput.fill_loop_runs v (dst+E) (2*cap)
    (CleanRAMOutput.fill_init u (dst+E) (2*cap) (by omega) hu1 hu2) (by omega)
  have hfill : Runs CleanRAMOutput.fillCode u t (16*cap+7) := by
    simpa [CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,
      show 1+5+(8*(2*cap)+1)=16*cap+7 by omega]
      using Runs.seq (block_runs CleanRAMOutput.fillInit u) ht
  have hreg (r : Reg) (hr : r∈[(16 : Reg),14,25,26]) : regVal t r=regVal u r := by
    apply congrArg Fin.val
    apply run_frame hfill
    apply CleanSuffixRAMInit.fill_preserves
    all_goals simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide
  have hrun : Runs code s t (16*cap+25) := by
    simpa [code,setup,show 1+17+(16*cap+7)=16*cap+25 by omega] using Runs.seq hu hfill
  exact ⟨t,hrun,⟨(hreg 16 (by decide)).trans huR.arcReg,(hreg 14 (by decide)).trans huR.payloadReg,
    (hreg 25 (by decide)).trans huR.indexReg,(hreg 26 (by decide)).trans huR.countReg⟩,
    empty_cells t (dst+E) cap hzero,fun p hp=>(htf p hp).trans (congrFun hum p),htb.trans hub⟩

#print axioms init_runs
end AssemblyP1.CleanRAMPayloadInit
