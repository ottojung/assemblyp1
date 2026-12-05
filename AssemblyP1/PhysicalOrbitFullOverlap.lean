import AssemblyP1.MoleculeLawTransport
import AssemblyP1.Section62PhysicalOrbitObjective
import AssemblyP1.Section62OrientedStrandFlow

/-! Connect the existing physical edge-orbit representation to the
signed Euler graph, with actual DNA words and exact unit-advance overlaps. -/
namespace AssemblyP1.PhysicalOrbitFullOverlap
open ResearchQuestions SourceFaithfulIs DNAMolecules OrientedRigidity
open BidirectedEulerian BidirectedEulerian.SignedBiGraph BidirectedWeightedEuler
open PhysicalUnitOverlap MoleculeLawTransport
open Section62Flow Section62OrientedStrandFlow Section62PhysicalEdgeOrbit
open scoped Classical BigOperators

abbrev Edge (L : ℕ) := BdEdge DNA (OStrand (DNARead L))

/-- The signed incidences of an ordered representative are its two
physical half-incidences. Reversing the representative swaps them. -/
def graph {L : ℕ} {E : Type} (rep : E → Edge L) :
    SignedBiGraph (DNARead L) E where
  endVtx e b := if b then (rep e).sy.1 else (rep e).sx.1
  endSgn e b := if b then (rep e).sy.2 else !(rep e).sx.2

/-- The physical incidence and adjacency predicates depend only on the
edge orbit, not on which of its two traversals was selected. -/
theorem support_adj_invariant {L : ℕ} {E : Type}
    (r s : E → Edge L) (h : ∀ e, physMk (r e)=physMk (s e))
    (U : Finset E) :
    (graph r).support U=(graph s).support U ∧
      (graph r).Adj U=(graph s).Adj U := by
  have hi (e : E) (v : DNARead L) :
      (graph r).Incident e v ↔ (graph s).Incident e v := by
    have he : RevRel (r e) (s e) := Quotient.exact (h e)
    rcases he with he | he
    · simp [Incident,graph,he]
    · simp [Incident,graph,he,Section62PhysicalHalfIncidence.reverseEdge,
        Section62PhysicalHalfIncidence.flip,or_comm]
  have ha (e : E) (u v : DNARead L) :
      ((graph r).endVtx e false=u ∧ (graph r).endVtx e true=v ∨
        (graph r).endVtx e true=u ∧ (graph r).endVtx e false=v) ↔
      ((graph s).endVtx e false=u ∧ (graph s).endVtx e true=v ∨
        (graph s).endVtx e true=u ∧ (graph s).endVtx e false=v) := by
    have he : RevRel (r e) (s e) := Quotient.exact (h e)
    rcases he with he | he
    · simp [graph,he]
    · simp [graph,he,Section62PhysicalHalfIncidence.reverseEdge,
        Section62PhysicalHalfIncidence.flip,or_comm]
  constructor
  · ext v
    unfold SignedBiGraph.support
    simp only [Set.mem_ofPred_eq,hi]
  · funext u v
    apply propext
    unfold Adj
    simp only [ha]

theorem connected_invariant {L : ℕ} {E : Type}
    (r s : E → Edge L) (h : ∀ e, physMk (r e)=physMk (s e))
    (U : Finset E) :
    (graph r).SupportConnected U ↔ (graph s).SupportConnected U := by
  obtain ⟨hs,ha⟩ := support_adj_invariant r s h U
  unfold SignedBiGraph.SupportConnected
  rw [hs,ha]

def WellFormed {L : ℕ} (e : Edge L) : Prop :=
  representative e.sx.1=e.sx.1 ∧ representative e.sy.1=e.sy.1 ∧
  e.sgnX=depSign e.sx ∧ e.sgnY=arrSign e.sy ∧ e.len=L-1 ∧
  winSuffix (oWord reverseComplement e.sx)=winPrefix (oWord reverseComplement e.sy)

theorem rc_overlap {L : ℕ} (u v : DNARead L)
    (h : winSuffix u=winPrefix v) :
    winSuffix (reverseComplement v)=winPrefix (reverseComplement u) := by
  funext i
  have hi := i.isLt
  have he := congrFun h (⟨L-2-i.val,by omega⟩ : Fin (L-1))
  unfold winSuffix winPrefix reverseComplement at *
  have h1 : (⟨i.val+1,by omega⟩ : Fin L).rev=⟨L-2-i.val,by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  have h2 : (⟨i.val,by omega⟩ : Fin L).rev=⟨L-2-i.val+1,by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  rw [h1,h2,he]

theorem graph_faithful {L : ℕ} {E : Type} (rep : E → Edge L)
    (h : ∀ e, WellFormed (rep e)) : Faithful (graph rep) := by
  constructor
  · rintro ⟨e,b⟩
    cases b
    · exact (h e).1
    · exact (h e).2.1
  · rintro ⟨e,b⟩
    cases b
    · change winSuffix (strand (rep e).sx.1 (!(!(rep e).sx.2))) =
        winPrefix (strand (rep e).sy.1 (rep e).sy.2)
      rw [Bool.not_not]
      exact (h e).2.2.2.2.2
    · change winSuffix (strand (rep e).sy.1 (!(rep e).sy.2)) =
        winPrefix (strand (rep e).sx.1 (!(rep e).sx.2))
      have hh := rc_overlap _ _ (h e).2.2.2.2.2
      rw [← oWord_oRc (reverseComplement_involutive L),
        ← oWord_oRc (reverseComplement_involutive L)] at hh
      exact hh

theorem pos_eq_phys_of_signs {L : ℕ} {E : Type} (rep : E → Edge L) (h : ∀ e, (rep e).sgnX=depSign (rep e).sx ∧ (rep e).sgnY=arrSign (rep e).sy)
    (e : E) (v : DNARead L) :
    posEdgeCount (graph rep) e v=physPos (v,false) (physMk (rep e)) := by
  rw [physPos_mk]
  unfold posEdgeCount posHalfCount Section62PhysicalHalfIncidence.posHalf
  simp only [halfVtx,halfSgn,graph,Bool.false_eq_true,ite_false,ite_true,
    Section62PhysicalHalfIncidence.cls,Prod.mk.injEq,and_true,(h e).1,(h e).2]
  cases hs : (rep e).sx.2 <;> cases ht : (rep e).sy.2 <;>
    simp [hs,ht,depSign,arrSign]

theorem neg_eq_phys_of_signs {L : ℕ} {E : Type} (rep : E → Edge L) (h : ∀ e, (rep e).sgnX=depSign (rep e).sx ∧ (rep e).sgnY=arrSign (rep e).sy)
    (e : E) (v : DNARead L) :
    negHalfCount (graph rep) (e,false) v+negHalfCount (graph rep) (e,true) v =
      physNeg (v,false) (physMk (rep e)) := by
  rw [physNeg_mk]
  unfold negHalfCount Section62PhysicalHalfIncidence.negHalf
  simp only [halfVtx,halfSgn,graph,Bool.false_eq_true,ite_false,ite_true,
    Section62PhysicalHalfIncidence.cls,Prod.mk.injEq,and_true,(h e).1,(h e).2]
  cases hs : (rep e).sx.2 <;> cases ht : (rep e).sy.2 <;>
    simp [hs,ht,depSign,arrSign]

theorem imbalance_eq_phys_of_signs {L : ℕ} {E : Type} (rep : E → Edge L)
    (h : ∀ e, (rep e).sgnX=depSign (rep e).sx ∧ (rep e).sgnY=arrSign (rep e).sy) (e : E) (v : DNARead L) :
    (graph rep).edgeImb e v =
      (physPos (v,false) (physMk (rep e)):ℤ)-(physNeg (v,false) (physMk (rep e)):ℤ) := by
  rw [← pos_eq_phys_of_signs rep h,← neg_eq_phys_of_signs rep h]
  unfold edgeImb signIndic posEdgeCount posHalfCount negHalfCount
  simp only [halfVtx,halfSgn,graph,Bool.false_eq_true,ite_false,ite_true]
  cases hs : (rep e).sx.2 <;> cases ht : (rep e).sy.2 <;>
    by_cases hx : (rep e).sx.1=v <;> by_cases hy : (rep e).sy.1=v <;>
    simp [hx,hy]

variable {E : Type} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
/-- Physical balance expressed directly in the old edge-orbit counts. -/
theorem balance_iff_physical_of_signs {L : ℕ} (rep : E → Edge L)
    (h : ∀ e, (rep e).sgnX=depSign (rep e).sx ∧ (rep e).sgnY=arrSign (rep e).sy) (f : E → ℕ) :
    WeightedBalanced (graph rep) f ↔
      ∀ v : DNARead L,
        (∑ e,f e*physPos (v,false) (physMk (rep e))) =
          ∑ e,f e*physNeg (v,false) (physMk (rep e)) := by
  unfold WeightedBalanced
  constructor
  · intro hb v
    have hv := hb v
    simp_rw [imbalance_eq_phys_of_signs rep h,mul_sub,Finset.sum_sub_distrib] at hv
    exact_mod_cast sub_eq_zero.mp hv
  · intro hb v
    have hv := hb v
    simp_rw [imbalance_eq_phys_of_signs rep h,mul_sub,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact_mod_cast hv

theorem pos_eq_phys {L : ℕ} {E : Type} (rep : E → Edge L) (h : ∀ e, WellFormed (rep e))
    (e : E) (v : DNARead L) :
    posEdgeCount (graph rep) e v=physPos (v,false) (physMk (rep e)) :=
  pos_eq_phys_of_signs rep (fun e => ⟨(h e).2.2.1,(h e).2.2.2.1⟩) e v

theorem neg_eq_phys {L : ℕ} {E : Type} (rep : E → Edge L) (h : ∀ e, WellFormed (rep e))
    (e : E) (v : DNARead L) :
    negHalfCount (graph rep) (e,false) v+negHalfCount (graph rep) (e,true) v =
      physNeg (v,false) (physMk (rep e)) :=
  neg_eq_phys_of_signs rep (fun e => ⟨(h e).2.2.1,(h e).2.2.2.1⟩) e v

theorem imbalance_eq_phys {L : ℕ} {E : Type} (rep : E → Edge L)
    (h : ∀ e, WellFormed (rep e)) (e : E) (v : DNARead L) :
    (graph rep).edgeImb e v =
      (physPos (v,false) (physMk (rep e)):ℤ)-(physNeg (v,false) (physMk (rep e)):ℤ) :=
  imbalance_eq_phys_of_signs rep (fun e => ⟨(h e).2.2.1,(h e).2.2.2.1⟩) e v

variable {E : Type} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
/-- Physical balance expressed directly in the old edge-orbit counts. -/
theorem balance_iff_physical {L : ℕ} (rep : E → Edge L)
    (h : ∀ e, WellFormed (rep e)) (f : E → ℕ) :
    WeightedBalanced (graph rep) f ↔
      ∀ v : DNARead L,
        (∑ e,f e*physPos (v,false) (physMk (rep e))) =
          ∑ e,f e*physNeg (v,false) (physMk (rep e)) :=
  balance_iff_physical_of_signs rep (fun e => ⟨(h e).2.2.1,(h e).2.2.2.1⟩) f

/-- Every connected nonzero balanced integral flow on distinct physical
full-overlap edge orbits has exactly its physical visit vector as the
molecule spectrum of a single circular DNA genome. -/
theorem physical_full_overlap_realization {L : ℕ} (hL : 0<L)
    (rep : E → Edge L) (hrep : ∀ e, WellFormed (rep e)) (f : E → ℕ)
    (hn : 0<∑ e,f e)
    (hb : ∀ v : DNARead L, (∑ e,f e*physPos (v,false) (physMk (rep e))) =
      ∑ e,f e*physNeg (v,false) (physMk (rep e)))
    (hc : (graph rep).SupportConnected (positiveEdges f)) :
    ∃ D : DNAGenome, D.len=∑ e,f e ∧ ∀ v,
      (encoding L).spectrum D v=∑ e,f e*physPos (v,false) (physMk (rep e)) := by
  obtain ⟨D,hlen,hcnt⟩ := full_overlap_flow_spectrum hL (graph rep)
    (graph_faithful rep hrep) f hn ((balance_iff_physical rep hrep f).mpr hb) hc
  refine ⟨D,hlen,fun v => ?_⟩
  rw [spectrum_eq_classCount,hcnt]
  unfold visitVector
  simp_rw [pos_eq_phys rep hrep]

#print axioms connected_invariant
#print axioms physical_full_overlap_realization
end AssemblyP1.PhysicalOrbitFullOverlap
