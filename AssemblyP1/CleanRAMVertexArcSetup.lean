import AssemblyP1.CleanRAMVertexBuild

/-! Controller handoff: preserve the edge count through the vertex
build, then rewind the actual compact-edge pointer for the arc scan.
No source-computed allocation address or graph size is loaded. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMVertexArcSetup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMCopy (Outside)

def vertexSetup : List Arith :=
  [.imm 0 5,.bin .mul 0 28 0,.bin .sub 25 24 0,
   .imm 0 0,.bin .add 16 24 0,.bin .add 27 28 0,.bin .add 26 29 0]

theorem vertex_setup_runs {w : ℕ} (s : State w) (src E L : ℕ)
    (h24 : regVal s 24=src+5*E) (h28 : regVal s 28=E) (h29 : regVal s 29=L)
    (hf : src+5*E+8<2^w) (hL : L<2^w) :
    ∃ t,Runs (block (vertexSetup.map Arith.instr)) s t 15 ∧
      CleanRAMVertexBuild.Start t (src+5*E) src L E ∧ regVal t 28=E ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w vertexSetup (regVal s) := by
    simp [vertexSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h24,h28,h29,
      show 5<2^w by omega,show E*5<2^w by omega,show src+5*E-E*5<2^w by omega,
      show 0<2^w by omega,show src+5*E<2^w by omega,show E<2^w by omega,hL]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines vertexSetup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,?_,hm,hb⟩ <;> rw [hv] <;>
    simp [vertexSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h24,h28,h29,Nat.mul_comm]

theorem endpoint_insert_preserves28 (suffix : Bool) :
    preserves 28 (CleanRAMVertexInsert.code suffix) :=
  ⟨CleanRAMVertexInsert.setup_preserves suffix 28 (by decide),
    CleanRAMDictionaryBlock.insert_preserves 28 (by decide)⟩

theorem vertex_preserves28 : preserves 28 CleanRAMVertexBuild.code := by
  have hinit : preserves 28 CleanRAMVertexBuild.initCode := by
    refine ⟨?_,CleanRAMDictionaryInit.alloc_preserves 28 (by decide),by simp [preserves,preservesInstr]⟩
    simp [CleanRAMVertexBuild.setup,block,preserves,preservesInstr]
  refine ⟨hinit,?_⟩
  change preserves 28 (CleanRAMVertexInsert.code false) ∧
    preserves 28 (CleanRAMVertexInsert.code true) ∧
    preserves 28 (block (CleanRAMVertexBuildStep.advance.map Arith.instr))
  exact ⟨endpoint_insert_preserves28 false,endpoint_insert_preserves28 true,by simp [CleanRAMVertexBuildStep.advance,block,preserves,preservesInstr,Arith.instr]⟩

def arcSetup : List Arith :=
  [.imm 0 5,.bin .mul 0 28 0,.bin .sub 25 25 0,
   .imm 0 0,.bin .add 27 28 0,.bin .add 24 16 0]

theorem arc_setup_runs {w : ℕ} (s : State w) (root src E L alloc next : ℕ)
    (hr : CleanRAMVertexInsert.Ready s root (src+5*E) L 0 alloc next)
    (h28 : regVal s 28=E) (hf : alloc+7*E+8<2^w) (hs : src+5*E≤ alloc) :
    ∃ t,Runs (block (arcSetup.map Arith.instr)) s t 13 ∧
      regVal t 23=root ∧ regVal t 16=alloc ∧ regVal t 25=src ∧ regVal t 24=alloc ∧
      regVal t 26=L-1 ∧ regVal t 27=E ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hsafe : Safe w arcSetup (regVal s) := by
    simp [arcSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h28,hr.rowReg,hr.allocReg,
      show 5<2^w by omega,show E*5<2^w by omega,show src+5*E-E*5<2^w by omega,
      show 0<2^w by omega,show E<2^w by omega,show alloc<2^w by omega]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines arcSetup s hsafe
  refine ⟨t,ht,?_,?_,?_,?_,?_,?_,hm,hb⟩ <;> rw [hv] <;>
    simp [arcSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h28,
      hr.rootReg,hr.rowReg,hr.lenReg,hr.allocReg,Nat.mul_comm]

#print axioms vertex_setup_runs
#print axioms arc_setup_runs
end AssemblyP1.CleanRAMVertexArcSetup
