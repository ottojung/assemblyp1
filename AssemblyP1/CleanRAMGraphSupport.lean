import AssemblyP1.CleanRAMGraphCompact

/-! Fixed support preprocessing: initialize, gather and compact.
All compact row addresses and the emitted edge count are obtained by
the executed instructions, starting from the actual sample dictionary. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphSupport
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphCells CleanRAMGraphCompactLoop CleanRAMDictionaryBlock
open CleanRAMPlacement CleanRAMTrieInsert CleanRAMTrieSeparation CleanFixedTrie
open CleanObservedIndex CleanReadDictionary ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def setup : List Arith := [.imm 3 4,.bin .mul 1 28 3,.bin .add 24 25 1]
def code : Code := .seq CleanRAMGraphGatherInit.code
  (.seq (block (setup.map Arith.instr)) CleanRAMGraphCompact.code)

theorem gather_preserves28 : preserves 28 CleanRAMGraphGatherInit.code := by
  have hinit : preserves 28 CleanRAMGraphGatherInit.initCode := by
    refine ⟨?_,CleanSuffixRAMInit.fill_preserves 28 (by decide) (by decide) (by decide) (by decide)⟩
    simp [CleanRAMGraphGatherInit.setup,block,preserves,preservesInstr,Arith.instr]
  have hlookup := CleanRAMGraphGatherStep.lookup_preserves 28 (by decide)
  have hscatter := CleanRAMGraphScatter.scatter_preserves 28 (by decide) (by decide) (by decide)
  refine ⟨hinit,?_⟩
  simp [CleanRAMGraphGatherLoop.code,CleanRAMGraphGatherStep.body,CleanRAMGraphGatherStep.setup,
    CleanRAMGraphGatherStep.advance,block,preserves,preservesInstr,Arith.instr,hlookup,hscatter]

theorem support_runs {A B C : ℕ} (s : State w) (root ptr base lo hi alloc : ℕ)
    (x : Fin A → DNARead L) (y : Fin B → DNARead L) (z : Fin C → DNARead L)
    (S : Finset ℕ) (d : Dictionary) (heq : d=build (sampleRecords x y z))
    (hr : CleanRAMGraphGatherStep.Ready s root ptr base L A)
    (hK : regVal s 28=d.next) (hL : 1≤L)
    (hlo : lo≤ ptr) (hhi : ptr+L*A≤ hi) (hinput : hi≤ base) (halloc : alloc≤ base)
    (hf : base+9*d.next<2^w) (hw : 4<2^w)
    (hd : DictAt s root 0 alloc d S)
    (hu : ∀ i,ReadAt s (ptr+i.val*L) (x i)) :
    ∃ t k,Runs code s t k ∧ k≤(13*L+93)*A+119*d.next+39 ∧
      regVal t 24=base+4*d.next+5*(edges d x).length ∧
      regVal t 28=(edges d x).length ∧
      DictAt t root 0 alloc d S ∧
      EdgeListAt t lo hi (base+4*d.next) (edges d x) ∧
      (∀ p,Outside p base (9*d.next) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  obtain ⟨v,j,hv,hj,hvr,hvd,hvc,hvf,hvb⟩ :=
    CleanRAMGraphGatherInit.gather_runs s root ptr base lo hi alloc x y z S d heq hr hK
      hL hlo hhi hinput halloc (by omega) hw hd hu
  have hv28 : regVal v 28=d.next := (congrArg Fin.val (run_frame hv gather_preserves28)).trans hK
  have hs : Safe w setup (regVal v) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hv28,hvr.baseReg,
      hw,show d.next*4<2^w by omega,show base+d.next*4<2^w by omega]
  obtain ⟨u,hsu,hureg,hum,hub⟩ := block_refines setup v hs
  have hu25 : regVal u 25=base := by
    rw [hureg]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hvr.baseReg]
  have hu24 : regVal u 24=base+4*d.next := by
    rw [hureg]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv28,hvr.baseReg,Nat.mul_comm]
  have hu28 : regVal u 28=d.next := by
    rw [hureg]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv28]
  have huc : CellsAt u lo hi base (edgeCells d x) := by
    intro i hi'
    apply cell_frame v u lo hi _ _ (hvc i hi') <;> intros <;> rw [hum]
  have hvalid : d.Valid := heq.symm ▸ CleanFixedTrie.build_valid _
  obtain ⟨t,k,ht,hk,ht24,ht28,htedges,htf,htb⟩ :=
    CleanRAMGraphCompact.compact_runs u base (base+4*d.next) lo hi d hvalid x
      hu25 hu24 hu28 huc (by omega) (by omega) (by omega) hw
  have hel := edges_length d x
  have hagr : AgreesOn v.mem t.mem S := by
    intro p hp i hi'
    have hpa := hvd.below p hp
    rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega),hum]
  have htd : DictAt t root 0 alloc d S :=
    ⟨treeAt_agrees v.mem t.mem S hagr _ _ hvd.tree hvd.nodes,hvd.nonnull,
      sep_agrees v.mem t.mem S hagr _ _ hvd.tree hvd.nodes hvd.sep,
      by rw [nodes_agrees v.mem t.mem S hagr _ _ hvd.tree hvd.nodes]; exact hvd.nodes,
      hvd.packed,hvd.below,hvd.above⟩
  refine ⟨t,1+j+(1+7+k),Runs.seq hv (Runs.seq hsu ht),by omega,ht24,ht28,htd,htedges,?_,
    htb.trans (hub.trans hvb)⟩
  intro p hp
  rw [htf _ (by unfold Outside at *; omega),hum,hvf _ (by unfold Outside at *; omega)]

/-- Concrete uniform linear budget when the dictionary is built from n
sample reads; the source entry count cannot exceed n. -/
theorem support_budget (n L A K : ℕ) (hL : 2≤L) (hA : A≤n) (hK : K≤n) :
    (13*L+93)*A+119*K+39≤119*n*L+39 ∧ 9*K≤9*n := by
  constructor
  · have h1 := Nat.mul_le_mul_left (13*L+93) hA
    have h2 := Nat.mul_le_mul_left 119 hK
    have h3 := Nat.mul_le_mul_left n hL
    nlinarith
  · omega

#print axioms support_runs
#print axioms support_budget
end AssemblyP1.CleanRAMGraphSupport
