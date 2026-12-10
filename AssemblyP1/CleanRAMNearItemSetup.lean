import AssemblyP1.CleanRAMNearHeaderRead

/-! Arrange the index/stream outputs for the already verified local-item
and score evaluator. The class and state arrays are used in place. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearItemSetup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMNearIndexLayout CleanRAMNearPrepare CleanRAMNearRegion
open CleanRAMNearMatch CleanRAMRegisterFrame
variable {w : ℕ}

def arrange : List Arith :=
  [.imm 6 0,.bin .add 7 21 6,.bin .add 8 28 6,.bin .add 19 27 6,
   .bin .add 10 25 6,.bin .add 28 31 6,.bin .add 12 8 6,
   .imm 6 20,.bin .mul 9 7 6,.imm 6 64,.bin .add 9 9 6,.bin .add 9 28 9,
   .imm 6 0,.bin .add 13 9 6,
   .imm 6 10,.bin .mul 22 7 6,.bin .add 22 9 22,
   .imm 6 25,.bin .mul 21 7 6,.bin .add 21 22 21,
   .imm 6 164,.bin .mul 11 7 6,.imm 6 95,.bin .add 11 11 6,.bin .add 11 28 11,
   .imm 14 1,.imm 15 4,.imm 18 5,.imm 23 0]

structure Arranged (s : State w) (base L G ep K R : ℕ) : Prop where
  readLen : regVal s 7=L
  height : regVal s 8=G
  items : regVal s 9=itemBase base L
  live : regVal s 19=K
  reps : regVal s 20=R
  repIDs : regVal s 21=repIDBase base L
  cells : regVal s 22=cellBase base L
  baseReg : regVal s 28=base
  base31 : regVal s 31=base
  idsPtr : regVal s 10=ep
  statePtr : regVal s 11=streamBase base L+(L-1)
  remaining : regVal s 12=G
  dst : regVal s 13=itemBase base L
  one : regVal s 14=1
  four : regVal s 15=4
  five : regVal s 18=5
  anchor : regVal s 23=0

set_option maxHeartbeats 1500000 in
theorem arrange_runs (s : State w) (base L G ep rp K R : ℕ)
    (hr : Exit s base L G ep rp K R) (hL : 1≤L) (hf : workEnd base L<2^w) :
    ∃ t,Runs (block (arrange.map Arith.instr)) s t 59 ∧
      Arranged t base L G ep K R ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hspace : base+166*L+96<2^w := by
    unfold workEnd streamBase indexLimit indexBase prepEnd repIDBase cellBase itemBase endAddr spillBase at hf
    omega
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have h4 : 4<2^w := by omega
  have h5 : 5<2^w := by omega
  have h10 : 10<2^w := by omega
  have h20 : 20<2^w := by omega
  have h25 : 25<2^w := by omega
  have h64 : 64<2^w := by omega
  have h95 : 95<2^w := by omega
  have h164 : 164<2^w := by omega
  have hG : G<2^w := hr.heightReg ▸ (s.get 28).isLt
  have hK : K<2^w := hr.liveReg ▸ (s.get 27).isLt
  have hE : ep<2^w := hr.classReg ▸ (s.get 25).isLt
  have hB : base<2^w := by omega
  have hLF : L<2^w := by omega
  have h20L : L*20<2^w := by omega
  have h20La : L*20+64<2^w := by omega
  have hi : base+(L*20+64)<2^w := by omega
  have h10L : L*10<2^w := by omega
  have hc : base+(L*20+64)+L*10<2^w := by omega
  have h25L : L*25<2^w := by omega
  have hp : base+(L*20+64)+L*10+L*25<2^w := by omega
  have h164L : L*164<2^w := by omega
  have h164La : L*164+95<2^w := by omega
  have hsaddr : base+(L*164+95)<2^w := by omega
  have hs : Safe w arrange (regVal s) := by
    simp [arrange,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.baseReg,
      hr.heightReg,hr.lengthReg,hr.liveReg,hr.classReg,
      h0,h1,h4,h5,h10,h20,h25,h64,h95,h164,hG,hK,hE,hB,hLF,h20L,h20La,hi,h10L,hc,h25L,hp,h164L,h164La,hsaddr]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines arrange s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [arrange,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.baseReg,
      hr.heightReg,hr.lengthReg,hr.liveReg,hr.classReg,hr.countReg,
      itemBase,cellBase,repIDBase,streamBase,indexLimit,indexBase,prepEnd,endAddr,spillBase] <;> omega

#print axioms arrange_runs
end AssemblyP1.CleanRAMNearItemSetup
