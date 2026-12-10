import AssemblyP1.CleanRAMVertexBuildStep

/-! The fixed edge loop performs two endpoint insertions per edge.
The source fold and the allocation/step bounds are proved together. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMVertexBuildLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMVertexInsert CleanRAMVertexBuildStep CleanRAMGraphCompactLoop
open CleanRAMDictionaryBlock (DictAt CountsBound)
open CleanFixedTrie CleanTrieHistogram CleanVertexIndex
open CleanRAMCopy (Outside)
open ResearchQuestions
variable {w L : ℕ}

def code : Code := .loop 27 CleanRAMVertexBuildStep.body

theorem fold_eq (es : List (E L)) (d : Dictionary) :
    es.foldl addEdge d=foldBuild (vertexRecords es) d := by
  induction es generalizing d with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    rfl

theorem edges_before (s t : State w) (readLo readHi row lo len : ℕ)
    (es : List (E L)) (hc : EdgeListAt s readLo readHi row es)
    (hrow : row+5*es.length≤lo) (hread : readHi≤lo) (hf : lo<2^w)
    (hframe : ∀ a,Outside a lo len → t.mem a=s.mem a) :
    EdgeListAt t readLo readHi row es := by
  induction es generalizing row with
  | nil => trivial
  | cons e es ih =>
    simp only [List.length_cons] at hrow
    exact ⟨edge_before s t readLo readHi row lo len e hc.1 (by omega) hread hf hframe,
      ih (row+5) hc.2 (by omega)⟩

set_option maxHeartbeats 1000000 in
theorem loop_runs (s : State w) (root row alloc lo readLo readHi m : ℕ)
    (es : List (E L)) (d : Dictionary) (S : Finset ℕ)
    (hr : CleanRAMVertexInsert.Ready s root row L es.length alloc d.next)
    (hd : DictAt s root lo alloc d S) (hcounts : CountsBound d m)
    (hc : EdgeListAt s readLo readHi row es)
    (hL : 2≤L) (hsep : readHi≤lo) (hrow : row+5*es.length≤lo)
    (hspace : alloc+16*(L-1)*es.length<2^w) (hm : m+2*es.length<2^w) :
    let d' := foldBuild (vertexRecords es) d
    ∃ t S' alloc' k,Runs code s t k ∧ k≤(242*(L-1)+200)*es.length+1 ∧
      CleanRAMVertexInsert.Ready t root (row+5*es.length) L 0 alloc' d'.next ∧
      DictAt t root lo alloc' d' S' ∧ CountsBound d' (m+2*es.length) ∧
      alloc≤alloc' ∧ alloc'≤alloc+16*(L-1)*es.length ∧
      (∀ a,Outside a lo (alloc'-lo) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  dsimp only
  rw [←fold_eq]
  induction es generalizing s row alloc m d S with
  | nil =>
    exact ⟨s,S,alloc,1,Runs.done hr.countReg,by simp,by simpa using hr,hd,
      by simpa using hcounts,le_rfl,by simp,fun _ _=>rfl,rfl⟩
  | cons e es ih =>
    have hrA : root∈S := CleanRAMTrieLink.mem_p_of_subset hd.nonnull hd.tree hd.nodes
    have hlo : lo≤alloc := by have := hd.above root hrA; have := hd.below root hrA; omega
    simp only [List.length_cons,Nat.mul_succ] at hrow hspace hm
    obtain ⟨u,S1,a1,j,hu,hj,hur,hud,huc,ha1,ha1',huf,hub⟩ :=
      body_runs s root row es.length alloc lo readLo readHi m e d S hr hd hcounts hc.1
        hL hsep (by omega) (by omega) (by omega)
    have htail := edges_before s u readLo readHi (row+5) lo (a1-lo) es hc.2
      (by omega) hsep (by omega) huf
    obtain ⟨t,S2,a2,k,ht,hk,htr,htd,htc,ha2,ha2',htf,htb⟩ :=
      ih u (row+5) a1 (m+2) (addEdge d e) S1 hur hud huc htail
        (by omega) (by omega) (by omega)
    have hgo : (s.get 27).val≠0 := by change regVal s 27≠0; rw [hr.countReg]; simp
    refine ⟨t,S2,a2,1+j+k,Runs.more hgo hu ht,?_,?_,htd,?_,by omega,?_,?_,htb.trans hub⟩
    · simp only [List.length_cons,Nat.mul_succ]; omega
    · rw [List.foldl_cons]
      convert htr using 1
      simp only [List.length_cons,Nat.mul_succ]; omega
    · rw [List.foldl_cons]
      exact (show m+2+2*es.length=m+2*(e::es).length by simp only [List.length_cons,Nat.mul_succ]; omega) ▸ htc
    · simp only [List.length_cons,Nat.mul_succ]; omega
    · intro a ha
      rw [htf a ha,huf a (by unfold Outside at *; omega)]

#print axioms loop_runs
end AssemblyP1.CleanRAMVertexBuildLoop
