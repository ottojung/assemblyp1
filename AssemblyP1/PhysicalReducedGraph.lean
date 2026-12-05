import AssemblyP1.PhysicalFlowML
import AssemblyP1.Section62ObservedMoleculeCount
import AssemblyP1.Section62ReversalInvolution

/-! The actual tagged, spelling-preserving reduced overlap graph for all
proper overlaps of length at least oMin, quotiented by physical reversal.
The reduction is the implemented equal-spelling detour rule, not an
assertion about the historical implementation. -/
namespace AssemblyP1.PhysicalReducedGraph

open ResearchQuestions SourceFaithfulIs DNAMolecules
open Section62Flow Section62OrientedStrandFlow Section62PhysicalEdgeOrbit
open Section62SpellingReductionCandidate Section62ObservedMoleculeCount
open PhysicalOrbitFullOverlap PhysicalGenomeFlow
open BidirectedEulerian BidirectedEulerian.SignedBiGraph
open scoped Classical BigOperators

abbrev Strand (L : ℕ) := OStrand (DNARead L)

def wordList {L : ℕ} (s : Strand L) : List DNA := List.ofFn (oWord reverseComplement s)

def vertices {L : ℕ} (verts : List (DNARead L)) : List (Strand L) := oVerts verts

def rawEdges (L oMin : ℕ) (verts : List (DNARead L)) : List (Edge L) :=
  oEdges List.ofFn reverseComplement L oMin verts

def reducedEdges (L oMin : ℕ) (verts : List (DNARead L)) : List (Edge L) :=
  transitivelyReducedSpelling (Strand L) wordList oRc L oMin (vertices verts)
    (rawEdges L oMin verts)

theorem wordList_length {L : ℕ} (s : Strand L) : (wordList s).length = L := by
  simp [wordList]

theorem strand_mem_iff {L : ℕ} (verts : List (DNARead L)) (s : Strand L) :
    s ∈ strandsOf oRc (vertices verts) ↔ s.1 ∈ verts := by
  unfold vertices
  rw [strandsOf_oVerts]
  obtain ⟨v,b⟩ := s
  cases b <;> simp

def rcList (w : List DNA) : List DNA := w.reverse.map complement

theorem rcList_involutive : Function.Involutive rcList := by
  intro w
  unfold rcList
  rw [← List.map_reverse,List.reverse_reverse,List.map_map]
  have he : complement ∘ complement = id := by
    funext x
    fin_cases x <;> rfl
  rw [he,List.map_id]

theorem rcList_ofFn {L : ℕ} (w : DNARead L) :
    rcList (List.ofFn w) = List.ofFn (reverseComplement w) := by
  unfold rcList
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map,List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
    unfold reverseComplement
    congr 1
    apply congrArg w
    apply Fin.ext
    simp [Fin.val_rev]
    omega

theorem wordList_rc {L : ℕ} (s : Strand L) :
    wordList (oRc s) = rcList (wordList s) := by
  unfold wordList
  rw [oWord_oRc (reverseComplement_involutive L),rcList_ofFn]

theorem rcList_suf {w : List DNA} {k : ℕ} :
    sufOf (rcList w) k = rcList (preOf w k) := by
  unfold sufOf preOf rcList
  simp only [List.length_map,List.length_reverse,← List.map_drop,List.drop_reverse]
  rw [show w.length-(w.length-k)=min k w.length by omega]
  by_cases h : k ≤ w.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega : w.length ≤ k), List.take_length]

theorem rcList_pre {w : List DNA} {k : ℕ} :
    preOf (rcList w) k = rcList (sufOf w k) := by
  unfold preOf sufOf rcList
  rw [← List.map_take,List.take_reverse]

theorem overlap_reversal {L : ℕ} (s t : Strand L) (k : ℕ) :
    sufOf (wordList s) k = preOf (wordList t) k ↔
    sufOf (wordList (oRc t)) k = preOf (wordList (oRc s)) k := by
  rw [wordList_rc,wordList_rc,rcList_suf,rcList_pre]
  constructor
  · intro h; rw [h]
  · intro h; exact (rcList_involutive.injective h).symm

theorem reverse_bdEdge {L : ℕ} (s t : Strand L) (k : ℕ) :
    Section62PhysicalHalfIncidence.reverseEdge (bdEdge (A:=DNA) oRep s t k) =
      bdEdge oRep (oRc t) (oRc s) k := by
  obtain ⟨v,b⟩ := s
  obtain ⟨u,c⟩ := t
  cases b <;> cases c <;> simp [Section62PhysicalHalfIncidence.reverseEdge,
    Section62PhysicalHalfIncidence.flip,bdEdge,oRc,oRep,sgnRep,sgnTgt]

theorem mem_raw_iff {L oMin : ℕ} (verts : List (DNARead L)) (e : Edge L) :
    e ∈ rawEdges L oMin verts ↔
      ∃ (s t : Strand L) (k : ℕ), s.1 ∈ verts ∧ t.1 ∈ verts ∧
        oMin ≤ k ∧ k < L ∧ sufOf (wordList s) k = preOf (wordList t) k ∧
        e=bdEdge oRep s t k := by
  unfold rawEdges oEdges overlapEdges
  simp only [List.mem_flatMap,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨k,⟨hk,hk'⟩,s,hs,t,ht,he⟩
    have hov : sufOf (wordList s) k = preOf (wordList t) k := by
      by_contra hn
      change e ∈ (if sufOf (wordList s) k = preOf (wordList t) k
        then [bdEdge oRep s t k] else []) at he
      simp [hn] at he
    refine ⟨s,t,k,(strand_mem_iff verts s).mp hs,(strand_mem_iff verts t).mp ht,
      hk',hk,hov,?_⟩
    change e ∈ (if sufOf (wordList s) k = preOf (wordList t) k
        then [bdEdge oRep s t k] else []) at he
    simpa [hov] using he
  · rintro ⟨s,t,k,hs,ht,hk,hk',hov,rfl⟩
    refine ⟨k,⟨hk',hk⟩,s,(strand_mem_iff verts s).mpr hs,t,(strand_mem_iff verts t).mpr ht,?_⟩
    change bdEdge oRep s t k ∈ (if sufOf (wordList s) k = preOf (wordList t) k
        then [bdEdge oRep s t k] else [])
    simp [hov]

theorem reverse_raw {L oMin : ℕ} (verts : List (DNARead L)) (e : Edge L)
    (he : e ∈ rawEdges L oMin verts) :
    Section62PhysicalHalfIncidence.reverseEdge e ∈ rawEdges L oMin verts := by
  obtain ⟨s,t,k,hs,ht,hk,hk',hov,rfl⟩ := (mem_raw_iff verts e).mp he
  rw [reverse_bdEdge]
  exact (mem_raw_iff verts _).mpr ⟨oRc t,oRc s,k,ht,hs,hk,hk',
    (overlap_reversal s t k).mp hov,rfl⟩

theorem reducible_reverse {L oMin : ℕ} (verts : List (DNARead L)) (e : Edge L) :
    isReducibleSpellingB (Strand L) wordList oRc L oMin (vertices verts)
      (Section62PhysicalHalfIncidence.reverseEdge e) = true ↔
    isReducibleSpellingB (Strand L) wordList oRc L oMin (vertices verts) e = true := by
  have go (a : Edge L) :
      isReducibleSpellingB (Strand L) wordList oRc L oMin (vertices verts) a = true →
      isReducibleSpellingB (Strand L) wordList oRc L oMin (vertices verts)
        (Section62PhysicalHalfIncidence.reverseEdge a) = true := by
    unfold isReducibleSpellingB
    simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.mem_range]
    rintro ⟨m,hm,k,hk,j,hj,⟨⟨⟨⟨hkmin,hjmin⟩,h1⟩,h2⟩,hlen⟩⟩
    refine ⟨oRc m,(strand_mem_iff verts _).mpr ((strand_mem_iff verts m).mp hm),
      j,hj,k,hk,⟨⟨⟨⟨hjmin,hkmin⟩,?_⟩,?_⟩,?_⟩⟩
    · exact (overlap_reversal m a.sy j).mp h2
    · exact (overlap_reversal a.sx m k).mp h1
    · change j+k=L+a.len
      omega
  constructor
  · intro h
    simpa only [Section62PhysicalHalfIncidence.reverseEdge_involutive e] using
      go (Section62PhysicalHalfIncidence.reverseEdge e) h
  · exact go e

theorem reverse_reduced {L oMin : ℕ} (verts : List (DNARead L)) (e : Edge L)
    (he : e ∈ reducedEdges L oMin verts) :
    Section62PhysicalHalfIncidence.reverseEdge e ∈ reducedEdges L oMin verts := by
  unfold reducedEdges transitivelyReducedSpelling at *
  obtain ⟨hraw,hnot⟩ := List.mem_filter.mp he
  apply List.mem_filter.mpr
  refine ⟨reverse_raw verts e hraw,?_⟩
  simp only [Bool.not_eq_true'] at hnot ⊢
  cases h : isReducibleSpellingB (Strand L) wordList oRc L oMin (vertices verts)
      (Section62PhysicalHalfIncidence.reverseEdge e)
  · rfl
  · have hh := (reducible_reverse (oMin:=oMin) verts e).mp h
    rw [hh] at hnot
    contradiction

noncomputable def orbitSet (L oMin : ℕ) (verts : List (DNARead L)) :
    Finset (PhysEdge DNA (DNARead L)) := (reducedEdges L oMin verts).toFinset.image physMk

abbrev OrbitID (L oMin : ℕ) (verts : List (DNARead L)) := ↥(orbitSet L oMin verts)

noncomputable def orbitRep {L oMin : ℕ} {verts : List (DNARead L)}
    (e : OrbitID L oMin verts) : Edge L :=
  Classical.choose (Finset.mem_image.mp e.property)

theorem orbitRep_mem {L oMin : ℕ} {verts : List (DNARead L)} (e : OrbitID L oMin verts) :
    orbitRep e ∈ reducedEdges L oMin verts :=
  List.mem_toFinset.mp (Classical.choose_spec (Finset.mem_image.mp e.property)).1

theorem orbitRep_correct {L oMin : ℕ} {verts : List (DNARead L)} (e : OrbitID L oMin verts) :
    physMk (orbitRep e)=e.val :=
  (Classical.choose_spec (Finset.mem_image.mp e.property)).2

noncomputable def physicalGraph (L oMin : ℕ) (verts : List (DNARead L)) :
    SignedBiGraph (DNARead L) (OrbitID L oMin verts) := graph orbitRep

noncomputable def traversal {L oMin : ℕ} {verts : List (DNARead L)}
    (h : Half (OrbitID L oMin verts)) : Edge L :=
  if h.2 then Section62PhysicalHalfIncidence.reverseEdge (orbitRep h.1) else orbitRep h.1

theorem traversal_mem {L oMin : ℕ} {verts : List (DNARead L)}
    (h : Half (OrbitID L oMin verts)) : traversal h ∈ reducedEdges L oMin verts := by
  unfold traversal
  split_ifs
  · exact reverse_reduced verts _ (orbitRep_mem h.1)
  · exact orbitRep_mem h.1

theorem traversal_sx {L oMin : ℕ} {verts : List (DNARead L)}
    (h : Half (OrbitID L oMin verts)) :
    (traversal h).sx = depTag (physicalGraph L oMin verts) h := by
  obtain ⟨e,b⟩ := h
  cases b <;> simp [traversal,depTag,physicalGraph,graph,halfVtx,halfSgn,
    Section62PhysicalHalfIncidence.reverseEdge,Section62PhysicalHalfIncidence.flip]

theorem traversal_sy {L oMin : ℕ} {verts : List (DNARead L)}
    (h : Half (OrbitID L oMin verts)) :
    (traversal h).sy = arrTag (physicalGraph L oMin verts) h := by
  obtain ⟨e,b⟩ := h
  cases b <;> simp [traversal,arrTag,physicalGraph,graph,halfVtx,halfSgn,
    BidirectedEulerian.flip,Section62PhysicalHalfIncidence.reverseEdge,
    Section62PhysicalHalfIncidence.flip]

theorem traversal_step {L oMin : ℕ} {verts : List (DNARead L)}
    (a b : Half (OrbitID L oMin verts))
    (h : (physicalGraph L oMin verts).ValidStep a b) :
    (traversal a).sy = (traversal b).sx := by
  rw [traversal_sy,traversal_sx]
  apply Prod.ext
  · exact h.1.symm
  · have he := h.2
    cases h1 : (physicalGraph L oMin verts).halfSgn b <;>
      cases h2 : (physicalGraph L oMin verts).halfSgn (flip a) <;> simp_all [arrTag,depTag]

#print axioms reverse_reduced
#print axioms traversal_step
end AssemblyP1.PhysicalReducedGraph
