import AssemblyP1.CleanSuffixRAMIndex
import AssemblyP1.CleanRAMCircularText

/-! Lay out the circular text, suffix rows and prefix tables in consecutive
scratch regions. Only the source address, scratch address and G,L are inputs. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMCircularSetup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanSuffixRAMIndexSetup
variable {w : ℕ}

def copySetup : List Arith :=
  [.imm 6 0,.bin .add 0 20 6,.bin .add 1 21 6,.bin .add 2 22 6,
   .imm 4 1,.bin .add 5 20 6,.bin .add 8 23 6]

def indexSetup : List Arith :=
  [.imm 6 1,.bin .add 26 22 23,.bin .sub 26 26 6,.bin .add 13 21 26,
   .imm 6 2,.bin .mul 25 26 6,.imm 6 1,.bin .add 25 25 6,
   .imm 6 8,.bin .mul 25 25 6,.bin .add 25 13 25,
   .imm 6 0,.bin .add 24 21 6,.bin .add 28 23 6,.bin .add 29 22 6]

theorem copy_setup_runs (s : State w) (src dst G L : ℕ)
    (h20 : regVal s 20=src) (h21 : regVal s 21=dst)
    (h22 : regVal s 22=G) (h23 : regVal s 23=L) (hw : 1<2^w) :
    ∃ t,Runs (block (copySetup.map Arith.instr)) s t 15 ∧
      CleanRAMCopy.Ready t src dst G ∧ regVal t 5=src ∧ regVal t 8=L ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hsrc : src<2^w := h20 ▸ (s.get 20).isLt
  have hdst : dst<2^w := h21 ▸ (s.get 21).isLt
  have hG : G<2^w := h22 ▸ (s.get 22).isLt
  have hL : L<2^w := h23 ▸ (s.get 23).isLt
  have h0 : 0<2^w := by omega
  have hs : Safe w copySetup (regVal s) := by
    simp [copySetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h20,h21,h22,h23,hsrc,hdst,hG,hL,h0,hw]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines copySetup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,?_,?_,hm,hb⟩ <;> rw [hv] <;>
    simp [copySetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h20,h21,h22,h23]

theorem index_setup_runs (s : State w) (dst G L : ℕ)
    (h21 : regVal s 21=dst) (h22 : regVal s 22=G) (h23 : regVal s 23=L)
    (hL : 1≤L)
    (hf : endAddr (dst+(G+L-1)+8*(2*(G+L-1)+1)) (G+L-1) (2*(G+L-1)+1) G<2^w) :
    ∃ t,Runs (block (indexSetup.map Arith.instr)) s t 31 ∧
      CleanSuffixRAMInit.Input t (dst+(G+L-1)) dst
        (dst+(G+L-1)+8*(2*(G+L-1)+1)) (G+L-1) ∧
      regVal t 28=L ∧ regVal t 29=G ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  simp only [endAddr,edgeOut,nodeOut,edges,nodes,next,heads] at hf
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have h2 : 2<2^w := by omega
  have h8 : 8<2^w := by omega
  have hsum : G+L<2^w := by omega
  have hM : G+L-1<2^w := by omega
  have hbase : dst+(G+L-1)<2^w := by omega
  have hdouble : (G+L-1)*2<2^w := by omega
  have hcap : (G+L-1)*2+1<2^w := by omega
  have hrows : ((G+L-1)*2+1)*8<2^w := by omega
  have hpre : dst+(G+L-1)+((G+L-1)*2+1)*8<2^w := by omega
  have hdst : dst<2^w := by omega
  have hG : G<2^w := by omega
  have hL' : L<2^w := by omega
  have hs : Safe w indexSetup (regVal s) := by
    simp [indexSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h21,h22,h23,
      h0,h1,h2,h8,hsum,hM,hbase,hdouble,hcap,hrows,hpre,hdst,hG,hL']
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines indexSetup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,?_,?_,hm,hb⟩ <;> rw [hv] <;>
    simp [indexSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h21,h22,h23]; omega

#print axioms copy_setup_runs
#print axioms index_setup_runs
end AssemblyP1.CleanSuffixRAMCircularSetup
