import AssemblyP1.CleanRAMAdjacencyInit

/-! Actual adjacency controller handoff. Recover edge count from the
final arc pointer and the arc allocation base, and use the terminal
count of the vertex trie as the number of vertices. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMAdjacencySetup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMAdjacencyStep
variable {w : ℕ}

def firstSetup : List Arith :=
  [.imm 0 7,.bin .sub 28 24 16,.bin .div 28 28 0,
   .imm 0 0,.bin .add 20 24 0,.bin .add 24 16 0,.bin .add 21 18 0,
   .bin .add 27 28 0]

theorem first_runs (s : State w) (src E K : ℕ)
    (h16 : regVal s 16=src) (h24 : regVal s 24=src+7*E) (h18 : regVal s 18=K)
    (hf : src+7*E+10*(K+1)<2^w) :
    ∃ t,Runs (block (firstSetup.map Arith.instr)) s t 17 ∧
      regVal t 16=src ∧ regVal t 24=src ∧ regVal t 20=src+7*E ∧
      regVal t 21=K ∧ regVal t 28=E ∧ regVal t 27=E ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w firstSetup (regVal s) := by
    simp [firstSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h16,h24,h18,
      show 7<2^w by omega,show 0<2^w by omega,show 7*E<2^w by omega,
      show E<2^w by omega,show src+7*E<2^w by omega,show src<2^w by omega,show K<2^w by omega]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines firstSetup s hs
  refine ⟨t,ht,?_,?_,?_,?_,?_,?_,hm,hb⟩ <;> rw [hreg] <;>
    simp [firstSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h24,h18]

def secondSetup : List Arith :=
  [.imm 0 1,.bin .add 0 21 0,.imm 1 5,.bin .mul 0 0 1,.bin .add 20 20 0,
   .imm 0 0,.bin .add 24 16 0,.bin .add 27 28 0]

theorem second_runs (s : State w) (src E K base : ℕ)
    (h16 : regVal s 16=src) (h20 : regVal s 20=base)
    (h21 : regVal s 21=K) (h28 : regVal s 28=E)
    (hf : base+10*(K+1)<2^w) (hs : src+7*E≤ base) :
    ∃ t,Runs (block (secondSetup.map Arith.instr)) s t 17 ∧
      regVal t 16=src ∧ regVal t 24=src ∧ regVal t 20=base+5*(K+1) ∧
      regVal t 21=K ∧ regVal t 28=E ∧ regVal t 27=E ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hsafe : Safe w secondSetup (regVal s) := by
    simp [secondSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h16,h20,h21,h28,
      show 1<2^w by omega,show 5<2^w by omega,show 0<2^w by omega,show K+1<2^w by omega,
      show (K+1)*5<2^w by omega,show base+(K+1)*5<2^w by omega,show src<2^w by omega,show E<2^w by omega]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines secondSetup s hsafe
  refine ⟨t,ht,?_,?_,?_,?_,?_,?_,hm,hb⟩ <;> rw [hreg] <;>
    simp [secondSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h16,h20,h21,h28,Nat.mul_comm]

theorem direction_preserves (incoming : Bool) (r : Reg) (hr : r=16 ∨ r=21 ∨ r=28) :
    preserves r (CleanRAMAdjacencyInit.code incoming) := by
  have hpush : preserves r CleanRAMAdjacencyPush.code := by
    apply CleanRAMAdjacencyPush.push_preserves
    rcases hr with rfl|rfl|rfl <;> decide
  have hread : preserves r (readCode (CleanRAMAdjacencySource.offset incoming)) := by
    apply read_preserves
    rcases hr with rfl|rfl|rfl <;> decide
  have hfill : preserves r CleanRAMOutput.fillCode := by
    apply CleanSuffixRAMInit.fill_preserves
    all_goals rcases hr with rfl|rfl|rfl <;> decide
  rcases hr with rfl|rfl|rfl <;>
    simp [CleanRAMAdjacencyInit.code,CleanRAMAdjacencyInit.initCode,CleanRAMAdjacencyInit.setup,
      CleanRAMAdjacencyLoop.code,CleanRAMAdjacencyStep.body,CleanRAMAdjacencyStep.advance,block,preserves,preservesInstr,Arith.instr,hpush,hread,hfill]

#print axioms first_runs
#print axioms second_runs
end AssemblyP1.CleanRAMAdjacencySetup
