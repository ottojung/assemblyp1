import AssemblyP1.PhysicalOrbitFullOverlap

/-! The full-overlap specialization of the actual tagged overlap
enumeration, quotiented by reversal with one variable per orbit.
The construction does not rely on chosen representative orientation. -/
namespace AssemblyP1.PhysicalOrbitGraph
open ResearchQuestions SourceFaithfulIs DNAMolecules OrientedRigidity
open BidirectedEulerian BidirectedEulerian.SignedBiGraph BidirectedWeightedEuler
open PhysicalOrbitFullOverlap PhysicalUnitOverlap
open Section62Flow Section62OrientedStrandFlow Section62PhysicalEdgeOrbit
open scoped Classical BigOperators

theorem full_list_overlap_iff {L : ℕ} (hL : 0<L) (u v : DNARead L) :
    sufOf (List.ofFn u) (L-1)=preOf (List.ofFn v) (L-1) ↔
      winSuffix u=winPrefix v := by
  unfold sufOf preOf
  simp only [List.length_ofFn,show L-(L-1)=1 by omega]
  constructor
  · intro h
    funext i
    have hi : i.val < ((List.ofFn u).drop 1).length := by
      simp only [List.length_drop,List.length_ofFn]
      exact i.isLt
    have hv : i.val < ((List.ofFn v).take (L-1)).length := by
      simp only [List.length_take,List.length_ofFn,Nat.min_eq_left (Nat.sub_le _ _)]
      exact i.isLt
    have he : ((List.ofFn u).drop 1)[i.val] = ((List.ofFn v).take (L-1))[i.val] :=
      List.getElem_of_eq h hi
    rw [List.getElem_drop,List.getElem_take,List.getElem_ofFn,List.getElem_ofFn] at he
    change u ⟨i.val+1,_⟩=v ⟨i.val,_⟩
    simpa only [Nat.add_comm] using he
  · intro h
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_drop,List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
      have hii : i < L-1 := by simpa only [List.length_drop,List.length_ofFn] using hi
      have he := congrFun h (⟨i,hii⟩ : Fin (L-1))
      change u ⟨i+1,_⟩=v ⟨i,_⟩ at he
      simpa only [Nat.add_comm] using he

def taggedEdges (L : ℕ) (verts : List (DNARead L)) : List (Edge L) :=
  oEdges List.ofFn reverseComplement L (L-1) verts

/-- Exact characterization of a raw tagged full-overlap edge, including
palindromic classes. This is the actual enumerator, not a surrogate. -/
theorem mem_taggedEdges_iff {L : ℕ} (hL : 0<L) (verts : List (DNARead L)) (e : Edge L) :
    e ∈ taggedEdges L verts ↔
      ∃ s t : OStrand (DNARead L), s.1 ∈ verts ∧ t.1 ∈ verts ∧
        winSuffix (oWord reverseComplement s)=winPrefix (oWord reverseComplement t) ∧
        e=bdEdge oRep s t (L-1) := by
  unfold taggedEdges oEdges overlapEdges
  simp only [List.mem_flatMap,List.mem_filter,List.mem_range,decide_eq_true_eq,strandsOf_oVerts]
  have htag (s : OStrand (DNARead L)) :
      s ∈ List.map (fun c => (c,false)) verts ++ List.map (fun c => (c,true)) verts ↔
        s.1 ∈ verts := by
    rcases s with ⟨c,b⟩
    cases b <;> simp
  constructor
  · rintro ⟨k,⟨hk,hk'⟩,s,hs,t,ht,he⟩
    have hk'' : k=L-1 := by omega
    subst k
    refine ⟨s,t,(htag s).mp hs,(htag t).mp ht,?_,?_⟩
    by_cases hov : sufOf (oTo List.ofFn reverseComplement s) (L-1) =
        preOf (oTo List.ofFn reverseComplement t) (L-1)
    · exact (full_list_overlap_iff hL _ _).mp hov
    · simp [hov] at he
    by_cases hov : sufOf (oTo List.ofFn reverseComplement s) (L-1) =
        preOf (oTo List.ofFn reverseComplement t) (L-1)
    · simpa [hov] using he
    · simp [hov] at he
  · rintro ⟨s,t,hs,ht,hov,rfl⟩
    refine ⟨L-1,⟨by omega,le_rfl⟩,s,(htag s).mpr hs,t,(htag t).mpr ht,?_⟩
    have he : sufOf (oTo List.ofFn reverseComplement s) (L-1) =
        preOf (oTo List.ofFn reverseComplement t) (L-1) :=
      (full_list_overlap_iff hL _ _).mpr hov
    simp [he]

theorem taggedEdges_wellFormed {L : ℕ} (hL : 0<L) (verts : List (DNARead L))
    (hv : ∀ w ∈ verts,representative w=w) (e : Edge L) (he : e ∈ taggedEdges L verts) :
    WellFormed e := by
  obtain ⟨s,t,hs,ht,hov,rfl⟩ := (mem_taggedEdges_iff hL verts e).mp he
  exact ⟨hv _ hs,hv _ ht,bdEdge_oRep_sgnX _ _ _,bdEdge_oRep_sgnY _ _ _,rfl,hov⟩

/-- One finite index per genuine physical reversal orbit. -/
noncomputable def orbitSet (L : ℕ) (verts : List (DNARead L)) :
    Finset (PhysEdge DNA (DNARead L)) :=
  (taggedEdges L verts).toFinset.image physMk

abbrev OrbitID (L : ℕ) (verts : List (DNARead L)) := ↥(orbitSet L verts)

noncomputable def orbitRep {L : ℕ} {verts : List (DNARead L)}
    (e : OrbitID L verts) : Edge L :=
  Classical.choose (Finset.mem_image.mp e.property)

theorem orbitRep_mem {L : ℕ} {verts : List (DNARead L)} (e : OrbitID L verts) :
    orbitRep e ∈ taggedEdges L verts :=
  List.mem_toFinset.mp (Classical.choose_spec (Finset.mem_image.mp e.property)).1

theorem orbitRep_correct {L : ℕ} {verts : List (DNARead L)} (e : OrbitID L verts) :
    physMk (orbitRep e)=e.val :=
  (Classical.choose_spec (Finset.mem_image.mp e.property)).2

/-- The physical full-overlap graph indexed by its exact orbit set. -/
noncomputable def physicalGraph (L : ℕ) (verts : List (DNARead L)) :
    SignedBiGraph (DNARead L) (OrbitID L verts) := graph orbitRep

/-- Actual finite physical graph: all connected nonzero balanced integral
flows have a single genome with precisely the class spectrum given by
their orbit-incidence totals. -/
theorem enumerated_flow_realization {L : ℕ} (hL : 0<L) (verts : List (DNARead L))
    (hv : ∀ w ∈ verts,representative w=w) (f : OrbitID L verts → ℕ)
    (hn : 0<∑ e,f e)
    (hb : ∀ v : DNARead L, (∑ e,f e*physPos (v,false) e.val) =
      ∑ e,f e*physNeg (v,false) e.val)
    (hc : (physicalGraph L verts).SupportConnected (positiveEdges f)) :
    ∃ D : DNAGenome, D.len=∑ e,f e ∧ ∀ v,
      (encoding L).spectrum D v=∑ e,f e*physPos (v,false) e.val := by
  have hrep (e : OrbitID L verts) : WellFormed (orbitRep e) :=
    taggedEdges_wellFormed hL verts hv _ (orbitRep_mem e)
  have hb' : ∀ v : DNARead L,
      (∑ e,f e*physPos (v,false) (physMk (orbitRep e))) =
        ∑ e,f e*physNeg (v,false) (physMk (orbitRep e)) := by
    simp_rw [orbitRep_correct]
    exact hb
  obtain ⟨D,hlen,hs⟩ := physical_full_overlap_realization hL orbitRep hrep f hn hb' hc
  simp_rw [orbitRep_correct] at hs
  exact ⟨D,hlen,hs⟩

#print axioms enumerated_flow_realization
end AssemblyP1.PhysicalOrbitGraph
