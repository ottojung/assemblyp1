import AssemblyP1.CleanRAMVertexInsert

/-! One vertex-build iteration inserts the prefix and suffix in source
order and advances the compact-edge cursor. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMVertexBuildStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMVertexInsert CleanRAMGraphCompactEmit CleanRAMGraphCompactLoop
open CleanRAMDictionaryBlock (DictAt CountsBound)
open CleanFixedTrie CleanCircularMatcher CleanRAMVertexEndpoint ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def advance : List Arith :=
  [.imm 4 5,.bin .add 25 25 4,.imm 4 1,.bin .sub 27 27 4]
def body : Code := .seq (CleanRAMVertexInsert.code false)
  (.seq (CleanRAMVertexInsert.code true) (block (advance.map Arith.instr)))

def addEdge (d : Dictionary) (p : DNARead L×Entry) : Dictionary :=
  ((d.add .first (readWord (endpoint false p.1))).1.add .first
    (readWord (endpoint true p.1))).1

theorem advance_runs (s : State w) (root row left alloc next : ℕ)
    (hr : CleanRAMVertexInsert.Ready s root row L (left+1) alloc next)
    (hrow : row+5<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 9 ∧
      CleanRAMVertexInsert.Ready t root (row+5) L left alloc next ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 27).isLt
    change regVal s 27<2^w at h
    rw [hr.countReg] at h
    omega
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.rowReg,hr.countReg,hrow,hl,show 5<2^w by omega,show 1<2^w by omega]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advance s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.rootReg,hr.rowReg,hr.lenReg,hr.countReg,hr.allocReg,hr.nextReg]

theorem edge_before (s t : State w) (readLo readHi row lo len : ℕ)
    (p : DNARead L×Entry) (hc : EdgeAt s readLo readHi row p)
    (hrow : row+5≤lo) (hread : readHi≤lo) (hf : lo<2^w)
    (hframe : ∀ a,Outside a lo len → t.mem a=s.mem a) :
    EdgeAt t readLo readHi row p := by
  apply edge_frame s t readLo readHi row p hc
  · intro i hi
    apply hframe
    left
    rw [encode_exact _ _ (by omega)]
    omega
  · intro i _ hi
    apply hframe
    left
    rw [encode_exact _ _ (by omega)]
    omega

set_option maxHeartbeats 1000000 in
theorem body_runs (s : State w) (root row left alloc lo readLo readHi m : ℕ)
    (p : DNARead L×Entry) (d : Dictionary) (S : Finset ℕ)
    (hr : CleanRAMVertexInsert.Ready s root row L (left+1) alloc d.next)
    (hd : DictAt s root lo alloc d S) (hcounts : CountsBound d m)
    (hc : EdgeAt s readLo readHi row p)
    (hL : 2≤L) (hsep : readHi≤lo) (hrow : row+5≤lo)
    (hspace : alloc+16*(L-1)<2^w) (hm : m+2<2^w) :
    ∃ t S' alloc' k,Runs body s t k ∧ k≤242*(L-1)+199 ∧
      CleanRAMVertexInsert.Ready t root (row+5) L left alloc' (addEdge d p).next ∧
      DictAt t root lo alloc' (addEdge d p) S' ∧ CountsBound (addEdge d p) (m+2) ∧
      alloc≤alloc' ∧ alloc'≤alloc+16*(L-1) ∧
      (∀ a,Outside a lo (alloc'-lo) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  have hrA : root∈S := CleanRAMTrieLink.mem_p_of_subset hd.nonnull hd.tree hd.nodes
  have hlo : lo≤alloc := by have := hd.above root hrA; have := hd.below root hrA; omega
  obtain ⟨u,S1,alloc1,j,hu,hj,hur,hud,huc,ha1,ha1',huf,hub⟩ :=
    CleanRAMVertexInsert.insert_runs s root row (left+1) alloc lo readLo readHi m p false d S
      hr hd hcounts hc hL hsep (by omega) (by omega)
  let d1 := (d.add .first (readWord (endpoint false p.1))).1
  have hue := edge_before s u readLo readHi row lo (alloc1-lo) p hc hrow hsep (by omega) huf
  obtain ⟨v,S2,alloc2,k,hv,hk,hvr,hvd,hvc,ha2,ha2',hvf,hvb⟩ :=
    CleanRAMVertexInsert.insert_runs u root row (left+1) alloc1 lo readLo readHi (m+1) p true d1 S1
      hur hud huc hue hL hsep (by omega) (by omega)
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs v root row left alloc2 (addEdge d p).next hvr (by omega)
  have htd : DictAt t root lo alloc2 (addEdge d p) S2 :=
    ⟨htm.symm ▸ hvd.tree,hvd.nonnull,htm.symm ▸ hvd.sep,htm.symm ▸ hvd.nodes,
      hvd.packed,hvd.below,hvd.above⟩
  refine ⟨t,S2,alloc2,1+j+(1+k+9),Runs.seq hu (Runs.seq hv ht),by omega,
    htr,htd,hvc,by omega,by omega,?_,htb.trans (hvb.trans hub)⟩
  intro a ha
  rw [htm,hvf _ ha,huf _ (by unfold Outside at *; omega)]

#print axioms body_runs
end AssemblyP1.CleanRAMVertexBuildStep
