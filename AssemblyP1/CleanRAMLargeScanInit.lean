import AssemblyP1.CleanRAMLargePersistent
import AssemblyP1.CleanRAMLargeUpdate

/-! Write the persistent large-scan descriptor from the actual caller
registers, initialize height zero, and set the empty incumbent.
The log base is the word just after the sixteen-cell reserved prefix. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeScanInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMLargeControlMem CleanRAMLargeControl CleanRAMSpill
open CleanRAMCopy (Outside)
variable {w : ℕ}

def headRegs : List Reg := [0,1,2,3]
def staticCode : Code := .seq (saveCode 0 headRegs) (saveCode 4 graphRegs)
def init : List Arith :=
  [.imm 28 0,.imm 23 1,.bin .add 23 4 23,
   .imm 24 0,.imm 25 0,.imm 26 0,.imm 27 0]
def initCode : Code := block (init.map Arith.instr)
def code : Code := .seq staticCode (.seq initCode CleanRAMLargeUpdate.writeCode)

structure Inputs (s : State w) (d n L K arc p C E hmax : ℕ) : Prop where
  base : regVal s 31=d
  nReg : regVal s 0=n
  LReg : regVal s 1=L
  KReg : regVal s 2=K
  logsReg : regVal s 3=d+16
  arcReg : regVal s 16=arc
  payloadReg : regVal s 14=p
  capacityReg : regVal s 27=C
  edgeReg : regVal s 28=E
  trainReg : regVal s 17=n/3
  capReg : regVal s 4=hmax

theorem static_runs (s : State w) (d n L K arc p C E hmax : ℕ)
    (hi : Inputs s d n L K arc p C E hmax) (hf : d+16<2^w) :
    ∃ t,Runs staticCode s t 75 ∧ StaticAt t d n L K (d+16) arc p C E ∧
      regVal t 31=d ∧ regVal t 4=hmax ∧
      (∀ x : Word w,Outside x d 9 → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hs : RegValues s headRegs [n,L,K,d+16] := by
    change [regVal s 0,regVal s 1,regVal s 2,regVal s 3]=_
    rw [hi.nReg,hi.LReg,hi.KReg,hi.logsReg]
  obtain ⟨u,hu,huh,huf,hub,hur⟩ :=
    store_runs s d 0 headRegs [n,L,K,d+16] hi.base (by simp [headRegs]; omega) (by decide) hs
  have hu31 := (hur 31 (by decide)).trans hi.base
  have hug : RegValues u graphRegs [arc,p,C,E,n/3] := by
    change [regVal u 16,regVal u 14,regVal u 27,regVal u 28,regVal u 17]=_
    rw [hur 16 (by decide),hur 14 (by decide),hur 27 (by decide),hur 28 (by decide),hur 17 (by decide),
      hi.arcReg,hi.payloadReg,hi.capacityReg,hi.edgeReg,hi.trainReg]
  obtain ⟨t,ht,htg,htf,htb,htr⟩ :=
    store_runs u d 4 graphRegs [arc,p,C,E,n/3] hu31 (by simp [graphRegs]; omega) (by decide) hug
  have hth : ValuesAt t d 0 [n,L,K,d+16] := by
    apply values_frame u t d 0 _ huh
    intro j hj
    apply htf
    left
    rw [encode_exact _ _ (by simp at hj; omega)]
    simp at hj
    omega
  refine ⟨t,Runs.seq hu ht,⟨hth,htg⟩,(htr 31 (by decide)).trans hu31,
    (htr 4 (by decide)).trans ((hur 4 (by decide)).trans hi.capReg),?_,htb.trans hub⟩
  intro x hx
  rw [htf x (by unfold Outside at *; simp [graphRegs]; omega),
    huf x (by unfold Outside at *; simp [headRegs]; omega)]

theorem init_runs (s : State w) (d hmax : ℕ)
    (h31 : regVal s 31=d) (h4 : regVal s 4=hmax)
    (hf : d+16<2^w) (hh : hmax+1<2^w) :
    ∃ t,Runs initCode s t 15 ∧
      regVal t 31=d ∧ regVal t 28=0 ∧ regVal t 23=hmax+1 ∧
      Inc.fromRegs t=Inc.empty ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w init (regVal s) := by
    simp [init,Safe,Arith.result,Arith.update,Arith.dst,natEval,h4,show 1<2^w by omega,hh]
  obtain ⟨t,ht,htr,htm,htb⟩ := block_refines init s hs
  refine ⟨t,ht,?_,?_,?_,?_,htm,htb⟩
  · rw [htr]
    simp [init,calculate,Arith.result,Arith.update,Arith.dst,natEval,h31]
  · rw [htr]
    simp [init,calculate,Arith.result,Arith.update,Arith.dst,natEval]
  · rw [htr]
    simp [init,calculate,Arith.result,Arith.update,Arith.dst,natEval,h4]
  · unfold Inc.fromRegs Inc.empty
    rw [htr]
    simp [init,calculate,Arith.result,Arith.update,Arith.dst,natEval]

theorem initialize_runs (s : State w) (d n L K arc p C E hmax : ℕ)
    (hi : Inputs s d n L K arc p C E hmax)
    (hf : d+16<2^w) (hh : hmax+1<2^w) :
    ∃ t,Runs code s t 143 ∧ StaticAt t d n L K (d+16) arc p C E ∧
      DynamicAt t d 0 (hmax+1) Inc.empty ∧ Inc.empty.Fits w ∧
      (∀ x : Word w,Outside x d 15 → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hus,hu31,hu4,huf,hub⟩ := static_runs s d n L K arc p C E hmax hi hf
  obtain ⟨v,hv,hv31,hv28,hv23,hvi,hvm,hvb⟩ := init_runs u d hmax hu31 hu4 hf hh
  obtain ⟨t,ht,htd,htf,htb⟩ := CleanRAMLargeUpdate.write_runs v d 0 (hmax+1) hv31 hv28 hv23 hf
  rw [hvi] at htd
  have hstatic : StaticAt t d n L K (d+16) arc p C E := by
    apply static_frame hus hf
    intro x hx
    rw [htf x (Or.inl hx),hvm]
  have hInc : Inc.empty.Fits w := by rw [←hvi]; exact inc_fits v
  refine ⟨t,Runs.seq hu (Runs.seq hv ht),hstatic,htd,hInc,?_,htb.trans (hvb.trans hub)⟩
  intro x hx
  rw [htf x (by unfold Outside at *; omega),hvm,huf x (by unfold Outside at *; omega)]

#print axioms initialize_runs
end AssemblyP1.CleanRAMLargeScanInit
