import AssemblyP1.CleanSuffixRAMBuildBound
import AssemblyP1.CleanSuffixRAMInitMarks

/-! Initialize the actual suffix store from arbitrary scratch memory.
The capacity is computed from the text length, not supplied by a caller.
Registers 13,24,25,26 carry base, input, prefix output and text length. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanSuffixAutomaton CleanSuffixArrayBuild CleanSuffixRAMWalk CleanSuffixRAMRedirect
open CleanSuffixRAMBuildStep CleanSuffixRAMBuildLoop
open CleanRAMCopy (Outside)
variable {w : ℕ}

def zeroSetup : List Arith :=
  [.imm 6 0,.bin .add 27 26 6,.bin .add 1 13 6,
   .imm 6 2,.bin .mul 2 26 6,.imm 6 1,.bin .add 2 2 6,
   .imm 6 8,.bin .mul 2 2 6]
def markSetup : List Arith :=
  [.imm 6 8,.bin .add 5 13 6,.imm 16 1,.imm 6 2,
   .bin .mul 26 27 6,.imm 6 8]
def readySetup : List Arith :=
  [.imm 0 0,.imm 15 1,.imm 19 1,.bin .add 26 27 0]
def advanceOut : List Arith := [.bin .add 25 25 15]
def code : Code :=
  .seq (block (zeroSetup.map Arith.instr))
    (.seq CleanRAMOutput.fillCode
      (.seq (block (markSetup.map Arith.instr))
        (.seq CleanSuffixRAMInitMarks.code
          (.seq (block (readySetup.map Arith.instr))
            (.seq (.prim (.store 25 0)) (block (advanceOut.map Arith.instr)))))))

structure Input (s : CleanRAMMachine.State w) (base inp out M : ℕ) : Prop where
  baseReg : regVal s 13=base
  inputReg : regVal s 24=inp
  outputReg : regVal s 25=out
  countReg : regVal s 26=M

theorem zero_setup_runs (s : CleanRAMMachine.State w) (base inp out M : ℕ)
    (hr : Input s base inp out M) (hf : base+8*(2*M+1)<2^w) :
    ∃ t,Runs (block (zeroSetup.map Arith.instr)) s t 19 ∧
      regVal t 1=base ∧ regVal t 2=8*(2*M+1) ∧
      regVal t 13=base ∧ regVal t 24=inp ∧ regVal t 25=out ∧
      regVal t 27=M ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have h2 : 2<2^w := by omega
  have h8 : 8<2^w := by omega
  have hm : M<2^w := by omega
  have hb : base<2^w := by omega
  have hm2 : M*2<2^w := by omega
  have hm3 : M*2+1<2^w := by omega
  have hm8 : (M*2+1)*8<2^w := by omega
  have hs : Safe w zeroSetup (regVal s) := by
    simp [zeroSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.baseReg,hr.countReg,h0,h1,h2,h8,hm,hb,hm2,hm3,hm8]
  obtain ⟨t,ht,hv,hm',hbits⟩ := block_refines zeroSetup s hs
  refine ⟨t,ht,?_,?_,?_,?_,?_,?_,hm',hbits⟩ <;> rw [hv] <;>
    simp [zeroSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.baseReg,hr.countReg,hr.inputReg,hr.outputReg]; omega

theorem fill_preserves (r : Reg) (h1 : r≠1) (h2 : r≠2) (h3 : r≠3) (h4 : r≠4) :
    preserves r CleanRAMOutput.fillCode := by
  simp [CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,CleanRAMOutput.fillLoop,
    CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,block,preserves,preservesInstr,h1,h2,h3,h4]

theorem mark_setup_runs (s : CleanRAMMachine.State w) (base M : ℕ)
    (h13 : regVal s 13=base) (h27 : regVal s 27=M) (hf : base+8*(2*M+1)<2^w) :
    ∃ t,Runs (block (markSetup.map Arith.instr)) s t 13 ∧
      CleanSuffixRAMInitMarks.Ready t (base+8) (2*M) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have h1 : 1<2^w := by omega
  have h2 : 2<2^w := by omega
  have h8 : 8<2^w := by omega
  have hb : base+8<2^w := by omega
  have hm : M*2<2^w := by omega
  have hs : Safe w markSetup (regVal s) := by
    simp [markSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h13,h27,h1,h2,h8,hb,hm]
  obtain ⟨t,ht,hv,hm',hbits⟩ := block_refines markSetup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,hm',hbits⟩ <;> rw [hv] <;>
    simp [markSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h13,h27]; omega

theorem initial_fields {N : ℕ} [NeZero N] (p : Fin N) (off : ℕ) :
    fieldOf ((start : Build N).store.get p) off =
      if p.val≠0 ∧ off=0 then 1 else 0 := by
  change fieldOf ((CleanSuffixExtend.Arr.ofFun (initial N)).get p) off=_
  rw [CleanSuffixExtend.Arr.get_ofFun]
  by_cases hp : p=0
  · subst p
    simp [initial]
    match off with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl
  · have hp' : p.val≠0 := fun h=>hp (Fin.ext h)
    match off with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => simp [initial,hp,hp',fieldOf,optVal]

theorem marks_mem {N : ℕ} [NeZero N] (s t : CleanRAMMachine.State w) (base : ℕ)
    (hf : base+8*N<2^w)
    (hz : ∀ i<8*N,s.mem (encode w (base+i))=encode w 0)
    (ho : ∀ i<N-1,t.mem (encode w (base+8+8*i))=encode w 1)
    (hframe : ∀ x,(∀ i<N-1,x≠encode w (base+8+8*i)) → t.mem x=s.mem x) :
    MemFrame base (start : Build N).store t.mem := by
  intro p off hoff
  have hp := p.isLt
  change off<8 at hoff
  change t.mem (encode w (base+8*p.val+off))=_
  rw [initial_fields]
  by_cases h : p.val≠0 ∧ off=0
  · rw [ite_eq_left h,h.2,Nat.add_zero]
    have he : base+8*p.val=base+8+8*(p.val-1) := by omega
    rw [he]
    exact ho _ (by omega)
  · rw [ite_eq_right h,hframe]
    · have hz' := hz (8*p.val+off) (by omega)
      simpa [Nat.add_assoc] using hz'
    · intro i hi he
      have hv := congrArg Fin.val he
      rw [encode_exact _ _ (by omega),encode_exact _ _ (by omega)] at hv
      apply h
      omega

#print axioms zero_setup_runs
#print axioms mark_setup_runs
#print axioms marks_mem
end AssemblyP1.CleanSuffixRAMInit
