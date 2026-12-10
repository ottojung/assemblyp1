import AssemblyP1.CleanSuffixRAMPositionTables

/-! After the suffix constructor, calculate all bucket/table/output
addresses from its actual live count and end-of-prefix cursor. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMIndexSetup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame
open CleanSuffixArrayBuild CleanSuffixRAMBuildStep
variable {w N : ℕ}

def heads (pref M : ℕ) := pref+M+1
def next (pref M : ℕ) := heads pref M+M+1
def nodes (pref M K : ℕ) := next pref M+K
def edges (pref M K : ℕ) := nodes pref M K+K
def nodeOut (pref M K : ℕ) := edges pref M K+K
def edgeOut (pref M K G : ℕ) := nodeOut pref M K+G
def endAddr (pref M K G : ℕ) := edgeOut pref M K G+G

def setup : List Arith :=
  [.imm 6 0,.bin .add 20 29 6,.bin .add 23 28 6,
   .bin .sub 21 25 19,.bin .add 24 25 6,.bin .add 25 24 19,
   .bin .add 29 25 15,.bin .add 22 29 15,.bin .add 26 15 6,
   .imm 6 1,.bin .sub 28 19 6]

theorem setup_runs (s : State w) (base inp pref L G : ℕ) (b : Build N)
    (hr : Ready s base inp (pref+b.len+1) 0 b)
    (h28 : regVal s 28=L) (h29 : regVal s 29=G)
    (hf : endAddr pref b.len b.live G<2^w) (hw : 1<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 23 ∧
      CleanSuffixRAMLabelTables.Input t base (heads pref b.len) (next pref b.len)
        (nodes pref b.len b.live) (edges pref b.len b.live) b.len L ∧
      CleanSuffixRAMPositionTables.Input t pref (edges pref b.len b.live) b.live L G ∧
      regVal t 26=b.live ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have hG : G<2^w := h29 ▸ (s.get 29).isLt
  have hL : L<2^w := h28 ▸ (s.get 28).isLt
  have hK : b.live<2^w := hr.liveReg ▸ (s.get 15).isLt
  have hsize : b.len<2^w := by unfold endAddr edgeOut nodeOut edges nodes next heads at hf; omega
  have hpref : pref<2^w := by unfold endAddr edgeOut nodeOut edges nodes next heads at hf; omega
  have hh : pref+b.len+1<2^w := by unfold endAddr edgeOut nodeOut edges nodes next heads at hf; omega
  have hn : pref+b.len+1+(b.len+1)<2^w := by unfold endAddr edgeOut nodeOut edges nodes next heads at hf; omega
  have hnodes : pref+b.len+1+(b.len+1)+b.live<2^w := by unfold endAddr edgeOut nodeOut edges nodes next heads at hf; omega
  have hedges : pref+b.len+1+(b.len+1)+b.live+b.live<2^w := by unfold endAddr edgeOut nodeOut edges nodes next heads at hf; omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.outputReg,hr.lengthReg,hr.liveReg,h28,h29,h0,hw,hG,hL,hK,hsize,hpref,hh,hn,hnodes,hedges]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines setup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,?_,hm,hb⟩ <;> rw [hv] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.baseReg,hr.outputReg,hr.lengthReg,hr.liveReg,h28,h29,heads,next,nodes,edges] <;> omega

#print axioms setup_runs
end AssemblyP1.CleanSuffixRAMIndexSetup
