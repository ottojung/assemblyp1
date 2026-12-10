import AssemblyP1.CleanRAMCopyBackward
import AssemblyP1.CleanRAMInput
import AssemblyP1.CleanRAMNumeric
import AssemblyP1.CleanRAMRegisterFrame

/-! The actual standard input is shifted once into a region above
32 controller words. Even overlapping source/destination intervals
are valid because the copy proceeds backwards. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMInputShift
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMInput CleanExplicitOutput
open CleanRAMCopy (Ready Outside)

def inputBase : ℕ := 32
def setup : List Arith :=
  [.bin .mul 2 30 26,.imm 4 1,.imm 5 0,.bin .add 0 2 5,
   .imm 5 32,.bin .add 1 2 5]
def code : Code := .seq (block (setup.map Arith.instr)) CleanRAMCopyBackward.code

theorem shift_runs {n L w : ℕ} (s : State w) (r : Input n L)
    (hn : regVal s 30=n) (hL : regVal s 26=L)
    (hin : InputRegion s 0 r) (hf : inputBase+n*L<2^w) :
    ∃ t,Runs code s t (12*(n*L)+15) ∧
      InputRegion t inputBase r ∧ regVal t 30=n ∧ regVal t 26=L ∧
      regVal t 9=regVal s 9 ∧
      (∀ a : Word w,Outside a inputBase (n*L) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  have hfit : 32+n*L<2^w := hf
  have hsafe : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hn,hL,
      show n*L<2^w by omega,show 1<2^w by omega,show 0<2^w by omega,
      show 32<2^w by omega,show n*L+32<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines setup s hsafe
  have hr : Ready u (0+n*L) (inputBase+n*L) (n*L) := by
    constructor <;> rw [hur] <;>
      simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hn,hL,inputBase,Nat.add_comm]
  obtain ⟨t,ht,_,hc,hm,hb⟩ :=
    CleanRAMCopyBackward.loop_runs u 0 inputBase (n*L) hr (by omega) hf (by omega)
  have hrun : Runs code s t (12*(n*L)+15) := by
    simpa [code,setup,show ∀ x : ℕ,1+13+(12*x+1)=12*x+15 by omega] using Runs.seq hu ht
  refine ⟨t,hrun,?_,?_,?_,?_,fun a ha=>(hm a ha).trans (congrFun hum a),hb.trans hub⟩
  · intro i j
    have hi := row_bound i 0 (L:=L)
    have hj := j.isLt
    have h := hc (i.val*L+j.val) (by omega)
    rw [hum] at h
    simpa [Nat.add_assoc] using h.trans (by simpa using hin i j)
  · exact (congrArg Fin.val (run_frame hrun (by simp [code,setup,CleanRAMCopyBackward.code,CleanRAMCopyBackward.body,CleanRAMCopyBackward.instrs,block,preserves,preservesInstr,Arith.instr] : preserves 30 code))).trans hn
  · exact (congrArg Fin.val (run_frame hrun (by simp [code,setup,CleanRAMCopyBackward.code,CleanRAMCopyBackward.body,CleanRAMCopyBackward.instrs,block,preserves,preservesInstr,Arith.instr] : preserves 26 code))).trans hL
  · exact congrArg Fin.val (run_frame hrun (by simp [code,setup,CleanRAMCopyBackward.code,CleanRAMCopyBackward.body,CleanRAMCopyBackward.instrs,block,preserves,preservesInstr,Arith.instr] : preserves 9 code))

#print axioms shift_runs
end AssemblyP1.CleanRAMInputShift
