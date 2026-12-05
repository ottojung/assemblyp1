import AssemblyP1.BidirectedWeightedEuler
import AssemblyP1.StrandCollapsedIdentifiability

/-! Exact circular realization for a physical signed full-overlap graph.
The two orientation tags are retained even at a self-complementary read.
All edge labels must be valid unit-advance overlaps in both traversals.
No claim is made here about arbitrary transitive-reduced overlaps. -/
namespace AssemblyP1.PhysicalUnitOverlap
open BidirectedEulerian BidirectedEulerian.SignedBiGraph BidirectedWeightedEuler
open ResearchQuestions SourceFaithfulIs DNAMolecules OrientedRigidity
open scoped Classical BigOperators

variable {E : Type} [Fintype E] [DecidableEq E]

def strand {L : ℕ} (v : DNARead L) (b : Bool) : DNARead L :=
  if b then reverseComplement v else v

def departure {L : ℕ} (G : SignedBiGraph (DNARead L) E) (h : Half E) : DNARead L :=
  strand (G.halfVtx h) (!G.halfSgn h)

def arrival {L : ℕ} (G : SignedBiGraph (DNARead L) E) (h : Half E) : DNARead L :=
  strand (G.halfVtx (flip h)) (G.halfSgn (flip h))

omit [Fintype E] [DecidableEq E] in
theorem seam {L : ℕ} (G : SignedBiGraph (DNARead L) E) (a b : Half E)
    (h : G.ValidStep a b) : arrival G a = departure G b := by
  unfold arrival departure
  rw [h.1,h.2,Bool.not_not]

/-- Graph vertices are canonical representatives and every allowed
traversal spells an exact one-letter advance. -/
def Faithful {L : ℕ} (G : SignedBiGraph (DNARead L) E) : Prop :=
  (∀ h, representative (G.halfVtx h) = G.halfVtx h) ∧
  (∀ h, winSuffix (departure G h) = winPrefix (arrival G h))

omit [Fintype E] [DecidableEq E] in
theorem departure_class {L : ℕ} (G : SignedBiGraph (DNARead L) E)
    (hG : Faithful G) (h : Half E) : representative (departure G h) = G.halfVtx h := by
  unfold departure strand
  split_ifs
  · rw [representative_reverseComplement,hG.1]
  · exact hG.1 h

/-- Convert a genuine signed cyclic trail into an indexed cyclic sequence
of overlapping words; works also for a one-edge tour. -/
theorem cyclic_step {V : Type} [Fintype V] [DecidableEq V]
    (G : SignedBiGraph V E) (hs : List (Half E))
    (h : G.IsClosedTrail hs) (i : Fin hs.length) :
    G.ValidStep (hs.get i) (hs.get ⟨(i.val+1)%hs.length,
      Nat.mod_lt _ (List.length_pos_of_ne_nil h.1)⟩) := by
  have hn := List.length_pos_of_ne_nil h.1
  by_cases hi : i.val+1 < hs.length
  · have hc := (List.isChain_iff_getElem.mp (G.isClosedTrail_chain h)) i.val hi
    simpa only [List.get_eq_getElem,Nat.mod_eq_of_lt hi] using hc
  · have hlast : i.val=hs.length-1 := by omega
    have hz : (i.val+1)%hs.length=0 := by
      rw [show i.val+1=hs.length by omega,Nat.mod_self]
    have hc := G.isClosedTrail_wrap h h.1
    rw [List.getLast_eq_getElem,List.head_eq_getElem] at hc
    simp only [List.get_eq_getElem,hz]; simpa only [hlast] using hc

/-- Each departure word of a signed full-overlap tour is an actual
circular read of the spelled genome, with no phantom words. -/
theorem tour_spells {L : ℕ} (hL : 0<L) (G : SignedBiGraph (DNARead L) E)
    (hG : Faithful G) (hs : List (Half E)) (h : G.IsClosedTrail hs) :
    ∃ D : DNAGenome, ∃ he : D.len=hs.length,
      ∀ i : Fin hs.length, D.window L (Fin.cast he.symm i) = departure G (hs.get i) := by
  let w : Fin hs.length → DNARead L := fun i => departure G (hs.get i)
  have hn := List.length_pos_of_ne_nil h.1
  have hadj (i : Fin hs.length) :
      winSuffix (w i) = winPrefix (w ⟨(i.val+1)%hs.length,Nat.mod_lt _ hn⟩) := by
    change winSuffix (departure G (hs.get i)) = _
    rw [hG.2, seam G _ _ (cyclic_step G hs h i)]
  let D : DNAGenome := ⟨hs.length,hn,PopulationReduction.spellWord hL w⟩
  refine ⟨D,rfl,fun i => ?_⟩
  exact PopulationReduction.spell_window w hn hL hadj i

/-- A connected balanced nonempty full-overlap flow has one exact circular
spelling of length equal to its total physical edge multiplicity. -/
theorem full_overlap_flow_spells {L : ℕ} (hL : 0<L)
    (G : SignedBiGraph (DNARead L) E) (hG : Faithful G) (f : E → ℕ)
    (hn : 0<∑ e,f e) (hb : WeightedBalanced G f)
    (hc : G.SupportConnected (positiveEdges f)) :
    ∃ hs : List (Half (Copy f)), (copies G f).IsEulerTrailOn Finset.univ hs ∧
      ∃ D : DNAGenome, ∃ he : D.len=hs.length,
        D.len=∑ e,f e ∧ ∀ i : Fin hs.length,
          D.window L (Fin.cast he.symm i)=departure G ((hs.get i).1.1,(hs.get i).2) := by
  obtain ⟨hs,hspec⟩ := integral_flow_tour G f hn hb hc
  have hcopy : Faithful (copies G f) := by
    refine ⟨fun h => hG.1 (h.1.1,h.2),fun h => hG.2 (h.1.1,h.2)⟩
  obtain ⟨D,he,hw⟩ := tour_spells hL (copies G f) hcopy hs hspec.1
  refine ⟨hs,hspec,D,he,?_,hw⟩
  have hcard : (usedEdges hs).card=hs.length := by
    unfold usedEdges
    rw [List.toFinset_card_of_nodup hspec.1.2.1,List.length_map]
  rw [hspec.2,Finset.card_univ,copy_card] at hcard
  exact he.trans hcard.symm

/-- Count positive half-incidences, including both ends of a loop. -/
def posHalfCount {L : ℕ} (G : SignedBiGraph (DNARead L) E) (h : Half E)
    (v : DNARead L) : ℕ :=
  if G.halfVtx h=v ∧ G.halfSgn h=true then 1 else 0

def negHalfCount {L : ℕ} (G : SignedBiGraph (DNARead L) E) (h : Half E)
    (v : DNARead L) : ℕ :=
  if G.halfVtx h=v ∧ G.halfSgn h=false then 1 else 0

def posEdgeCount {L : ℕ} (G : SignedBiGraph (DNARead L) E) (e : E)
    (v : DNARead L) : ℕ := posHalfCount G (e,false) v + posHalfCount G (e,true) v

def visitVector {L : ℕ} (G : SignedBiGraph (DNARead L) E) (f : E → ℕ)
    (v : DNARead L) : ℕ := ∑ e,f e*posEdgeCount G e v

omit [Fintype E] [DecidableEq E] in
theorem posEdge_as_half {L : ℕ} (G : SignedBiGraph (DNARead L) E)
    (h : Half E) (v : DNARead L) :
    posEdgeCount G h.1 v=posHalfCount G h v+posHalfCount G (flip h) v := by
  obtain ⟨e,b⟩ := h
  cases b <;> simp [posEdgeCount,add_comm]

omit [Fintype E] [DecidableEq E] in
theorem half_pair {L : ℕ} (G : SignedBiGraph (DNARead L) E)
    (h : Half E) (v : DNARead L) :
    posHalfCount G h v+negHalfCount G h v=if G.halfVtx h=v then 1 else 0 := by
  by_cases hv : G.halfVtx h=v
  · cases he : G.halfSgn h <;> simp [posHalfCount,negHalfCount,hv,he]
  · simp [posHalfCount,negHalfCount,hv]

omit [Fintype E] [DecidableEq E] in
theorem seam_half_count {L : ℕ} (G : SignedBiGraph (DNARead L) E)
    (a b : Half E) (h : G.ValidStep a b) (v : DNARead L) :
    posHalfCount G (flip a) v=negHalfCount G b v := by
  unfold posHalfCount negHalfCount
  rw [h.1,h.2]
  cases G.halfSgn (flip a) <;> simp

/-- Every physical edge copy occurs at a unique tour index. -/
noncomputable def tourIndexEquiv {V : Type} [Fintype V] [DecidableEq V]
    (G : SignedBiGraph V E) (hs : List (Half E)) (h : G.IsEulerTrailOn Finset.univ hs) :
    Fin hs.length ≃ E := by
  apply Equiv.ofBijective (fun i => (hs.get i).1)
  constructor
  · intro i j hij
    have hh := (List.nodup_iff_injective_getElem.mp h.1.2.1)
      (a₁:=Fin.cast (List.length_map (as:=hs) (fun h : Half E => h.1)).symm i) (a₂:=Fin.cast (List.length_map (as:=hs) (fun h : Half E => h.1)).symm j)
      (by simpa only [List.getElem_map,List.get_eq_getElem,Fin.val_cast] using hij)
    exact Fin.cast_injective _ hh
  · intro e
    have he : e ∈ usedEdges hs := by rw [h.2]; simp
    obtain ⟨a,ha,hae⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
    exact ⟨i,by change (hs.get i).1=e; rw [hi,hae]⟩

/-- The count of visits to a class is the positive signed incidence total
on the physical edge copies, not a count of both oriented representatives. -/
theorem tour_visits_eq_positive {L : ℕ} (G : SignedBiGraph (DNARead L) E)
    (hs : List (Half E)) (h : G.IsEulerTrailOn Finset.univ hs) (v : DNARead L) :
    (∑ i : Fin hs.length, if G.halfVtx (hs.get i)=v then 1 else 0) =
      ∑ e,posEdgeCount G e v := by
  classical
  have hn := List.length_pos_of_ne_nil h.1.1
  let rot := finRotate hs.length
  have hrot (i : Fin hs.length) :
      rot i=⟨(i.val+1)%hs.length,Nat.mod_lt _ hn⟩ := by
    apply Fin.ext
    rw [finRotate_apply,Fin.val_add]
    change (i.val+1%hs.length)%hs.length=(i.val+1)%hs.length
    rw [Nat.add_mod_mod]
  have he (i : Fin hs.length) :
      posHalfCount G (flip (hs.get i)) v=negHalfCount G (hs.get (rot i)) v := by
    rw [hrot]
    exact seam_half_count G _ _ (cyclic_step G hs h.1 i) v
  symm
  calc
    _ = ∑ i : Fin hs.length, posEdgeCount G (hs.get i).1 v := by
      exact ((tourIndexEquiv G hs h).sum_comp (fun e => posEdgeCount G e v)).symm
    _ = (∑ i : Fin hs.length,posHalfCount G (hs.get i) v) +
          ∑ i : Fin hs.length,posHalfCount G (flip (hs.get i)) v := by
      simp_rw [posEdge_as_half,Finset.sum_add_distrib]
    _ = (∑ i : Fin hs.length,posHalfCount G (hs.get i) v) +
          ∑ i : Fin hs.length,negHalfCount G (hs.get i) v := by
      simp_rw [he]
      rw [Equiv.sum_comp rot (fun i => negHalfCount G (hs.get i) v)]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      simp_rw [half_pair]

omit [DecidableEq E] in
theorem copies_visit_eq {L : ℕ} (G : SignedBiGraph (DNARead L) E)
    (f : E → ℕ) (v : DNARead L) :
    ∑ e : Copy f,posEdgeCount (copies G f) e v=visitVector G f v := by
  rw [Fintype.sum_sigma]
  unfold visitVector
  apply Finset.sum_congr rfl
  intro e _
  change (∑ _i : Fin (f e),posEdgeCount G e v)=_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp

/-- The exact molecule spectrum of a circular genome, counted by starts. -/
def classCount (D : DNAGenome) (L : ℕ) (v : DNARead L) : ℕ :=
  ∑ i : Fin D.len, if representative (D.window L i)=v then 1 else 0

/-- The physical visit vector of a connected balanced integral full-overlap
flow is the actual complete molecule spectrum of a single circular genome. -/
theorem full_overlap_flow_spectrum {L : ℕ} (hL : 0<L)
    (G : SignedBiGraph (DNARead L) E) (hG : Faithful G) (f : E → ℕ)
    (hn : 0<∑ e,f e) (hb : WeightedBalanced G f)
    (hc : G.SupportConnected (positiveEdges f)) :
    ∃ D : DNAGenome, D.len=∑ e,f e ∧ ∀ v,classCount D L v=visitVector G f v := by
  obtain ⟨hs,hspec,D,he,hlen,hw⟩ := full_overlap_flow_spells hL G hG f hn hb hc
  refine ⟨D,hlen,fun v => ?_⟩
  unfold classCount
  rw [← (Fin.castOrderIso he.symm).toEquiv.sum_comp
    (fun i : Fin D.len => if representative (D.window L i)=v then (1:ℕ) else 0)]
  change (∑ i : Fin hs.length, if representative (D.window L (Fin.cast he.symm i))=v then 1 else 0) = _
  simp_rw [hw,departure_class G hG]
  have h := tour_visits_eq_positive (copies G f) hs hspec v
  rw [copies_visit_eq] at h
  exact h

#print axioms full_overlap_flow_spectrum
#print axioms full_overlap_flow_spells
end AssemblyP1.PhysicalUnitOverlap
