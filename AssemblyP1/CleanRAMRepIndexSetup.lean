import AssemblyP1.CleanRAMRepresentatives
import AssemblyP1.CleanSuffixRAMCircularIndex

/-! Calculate representative-stage addresses from the actual output
cursor and live count of the suffix-index program. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRepIndexSetup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMJunctionInit
variable {w : ℕ}

def setup : List Arith :=
  [.imm 6 0,.bin .add 26 25 6,.bin .add 27 15 6,.bin .add 28 20 6,
   .imm 6 2,.bin .mul 5 20 6,.bin .sub 24 26 5,.bin .sub 25 26 20,
   .imm 6 4,.bin .mul 5 15 6,.bin .add 30 26 5]

theorem setup_runs (s : State w) (endp K G src : ℕ)
    (h15 : regVal s 15=K) (h20 : regVal s 20=G)
    (h25 : regVal s 25=endp) (h31 : regVal s 31=src)
    (hG : 2*G≤endp) (hf : endp+4*K+G<2^w) (hw : 4<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 23 ∧
      Input t (endp-2*G) (endp-G) endp K G ∧
      regVal t 30=endp+4*K ∧ regVal t 31=src ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have h2 : 2<2^w := by omega
  have hK : K<2^w := by omega
  have hG' : G<2^w := by omega
  have hp : endp<2^w := by omega
  have hm : G*2<2^w := by omega
  have hsub : endp-G*2<2^w := by omega
  have hsub' : endp-G<2^w := by omega
  have hk : K*4<2^w := by omega
  have haddr : endp+K*4<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h15,h20,h25,
      h0,h2,hK,hG',hp,hm,hsub,hsub',hk,haddr,hw]
  obtain ⟨t,ht,hreg,hm',hb⟩ := block_refines setup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_⟩,?_,?_,hm',hb⟩ <;> rw [hreg] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h15,h20,h25,h31,Nat.mul_comm]

#print axioms setup_runs
end AssemblyP1.CleanRAMRepIndexSetup
