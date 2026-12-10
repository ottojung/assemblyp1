import AssemblyP1.CleanRAMNearIndexLayout
import AssemblyP1.CleanRAMCircularStream

/-! Prepare the circular matcher scan using the fixed scratch layout and
the actual candidate height. The already constructed class and representative
arrays need not be copied or rebuilt by the matcher. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearMatchSetup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMNearIndexLayout CleanRAMNearPrepare CleanRAMNearRegion
open CleanRAMStreamStep5 (cntR ptrR outR stR oneR rowBaseR)
variable {w : ℕ}

-- 31=candidate base, 28=height, 21=L, 22=AC row base.
-- Preserve the class address (25), live count (27), rep address (30),
-- and move the rep count from 18 to 20 before initializing the stream.
def setup : List Arith :=
  [.imm 6 0,.bin .add 20 18 6,.imm 10 0,
   .imm 6 57,.bin .mul 15 21 6,.imm 6 64,.bin .add 15 15 6,.bin .add 15 31 15,
   .imm 6 106,.bin .mul 16 21 6,.imm 6 32,.bin .add 16 16 6,.bin .add 16 15 16,
   .bin .add 17 28 21,.imm 18 1,.bin .sub 17 17 18,
   .imm 6 0,.bin .add 19 22 6]

structure Input (s : State w) (base L G row ep rp K R : ℕ) : Prop where
  baseReg : regVal s 31=base
  lengthReg : regVal s 21=L
  heightReg : regVal s 28=G
  rowReg : regVal s 22=row
  classReg : regVal s 25=ep
  repReg : regVal s 30=rp
  liveReg : regVal s 27=K
  countReg : regVal s 18=R

structure Ready (s : State w) (base L G row ep rp K R : ℕ) : Prop where
  baseReg : regVal s 31=base
  lengthReg : regVal s 21=L
  heightReg : regVal s 28=G
  classReg : regVal s 25=ep
  repReg : regVal s 30=rp
  liveReg : regVal s 27=K
  countReg : regVal s 20=R
  textReg : regVal s ptrR=indexBase base L
  outputReg : regVal s outR=streamBase base L
  leftReg : regVal s cntR=G+L-1
  stateReg : regVal s stR=0
  oneReg : regVal s oneR=1
  rowReg : regVal s rowBaseR=row

theorem setup_runs (s : State w) (base L G row ep rp K R : ℕ)
    (hr : Input s base L G row ep rp K R)
    (hL : 1≤L) (hG : G≤2*L) (hf : workEnd base L<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 37 ∧
      Ready t base L G row ep rp K R ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hspace : base+166*L+96<2^w := by
    unfold workEnd streamBase indexLimit indexBase prepEnd repIDBase cellBase itemBase endAddr spillBase at hf
    omega
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have h32 : 32<2^w := by omega
  have h57 : 57<2^w := by omega
  have h64 : 64<2^w := by omega
  have h106 : 106<2^w := by omega
  have hR : R<2^w := hr.countReg ▸ (s.get 18).isLt
  have hrow : row<2^w := hr.rowReg ▸ (s.get 22).isLt
  have h57L : L*57<2^w := by omega
  have h57La : L*57+64<2^w := by omega
  have htext : base+(L*57+64)<2^w := by omega
  have h106L : L*106<2^w := by omega
  have h106La : L*106+32<2^w := by omega
  have hout : base+(L*57+64)+(L*106+32)<2^w := by omega
  have hsum : G+L<2^w := by omega
  have hM : G+L-1<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.baseReg,hr.lengthReg,hr.heightReg,hr.rowReg,hr.countReg,
      h0,h1,h32,h57,h64,h106,hR,hrow,h57L,h57La,htext,h106L,h106La,hout,hsum,hM]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines setup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.baseReg,hr.lengthReg,hr.heightReg,hr.rowReg,hr.classReg,hr.repReg,hr.liveReg,hr.countReg,
      cntR,ptrR,outR,stR,oneR,rowBaseR,indexBase,streamBase,indexLimit,prepEnd,repIDBase,cellBase,itemBase,endAddr,spillBase] <;> omega

#print axioms setup_runs
end AssemblyP1.CleanRAMNearMatchSetup
