import AssemblyP1.HistoricalSupportFeasibility
import AssemblyP1.SameLength62Uniqueness

/-! The historical observed-only fixed-length rotation-uniqueness corollary.
The candidate class is exactly the circular genomes whose full support equals
the observed set. No placement-feasibility implication or likelihood
restriction beyond that support universe is assumed. -/
namespace AssemblyP1.HistoricalObservedOnlyUniqueness

open SourceFaithfulIs HistoricalCovers HistoricalSharedEndpoint
open HistoricalFeasibilityIngredients HistoricalWindowExcursion
open HistoricalSupportFeasibility OrientedRigidity Finset

variable {α : Type} [DecidableEq α]

theorem incident_support_eq_nodes (S : Genome α) (L : ℕ) :
    incident (support S.len_pos S.sym : Finset (Fin L → α)) =
      (genomeNodes S.len_pos S.sym : Finset (Fin (L-1) → α)) := by
  ext v
  constructor
  · intro hv
    unfold incident at hv
    rcases Finset.mem_union.mp hv with hp | hs
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
      exact (mem_nodes_of_mem_support _ _ w hw).1
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hs
      exact (mem_nodes_of_mem_support _ _ w hw).2
  · intro hv
    unfold genomeNodes at hv
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨S.window L t,Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,?_⟩
    funext k
    rfl

theorem support_nonempty (S : Genome α) (L : ℕ) :
    (support S.len_pos S.sym : Finset (Fin L → α)).Nonempty :=
  ⟨S.window L ⟨0,S.len_pos⟩,Finset.mem_image.mpr ⟨⟨0,S.len_pos⟩,Finset.mem_univ _,rfl⟩⟩

/-- Any positive-length circular candidate with exactly the observed read
support forces that support to equal the truth's. -/
theorem candidate_forces_complete_support (S D : Genome α) (L : ℕ)
    (W : Finset (Fin L → α)) (hL : 2 ≤ L) (hLS : L ≤ S.len)
    (hf : Feasible S L W) (hsub : W ⊆ support S.len_pos S.sym)
    (hD : support D.len_pos D.sym = W) :
    W = support S.len_pos S.sym := by
  apply historical_feasible_support S L W hL hLS hf
  · rw [← hD]
    exact support_nonempty D L
  · exact hsub
  · rw [← hD,incident_support_eq_nodes]
    exact truth_strongly_connected D.len_pos D.sym

omit [DecidableEq α] in
/-- A strict cyclic interleaving is one of the two orientations of the
historical shared-middle-endpoint interleaving. -/
theorem strict_interleaved_shared (S : Genome α) (a b c d : Fin S.len)
    (h : Interleaved S a b c d) :
    InterleavedShared S a b c d ∨ InterleavedShared S a b d c := by
  have hne (x y : Fin S.len) (hne : x ≠ y) : distance S a x ≠ distance S a y := by
    intro he
    apply hne
    rw [← advance_distance S a x, ← advance_distance S a y,he]
  have hpos (x : Fin S.len) (hx : a ≠ x) : 0 < distance S a x := by
    by_contra! hn
    have hz : distance S a x = 0 := by omega
    apply hx
    rw [← advance_distance S a x,hz,advance_zero]
  rcases Interleaved.cases h with ⟨hc,hd⟩ | ⟨hd,hc⟩
  · left
    change 0 < distance S a c ∧ distance S a c < distance S a b at hc
    change ¬(0 < distance S a d ∧ distance S a d < distance S a b) at hd
    have hp := hpos d h.1.2.2.1
    have hn := hne b d h.1.2.2.2.2.1
    unfold InterleavedShared
    omega
  · right
    change 0 < distance S a d ∧ distance S a d < distance S a b at hd
    change ¬(0 < distance S a c ∧ distance S a c < distance S a b) at hc
    have hp := hpos c h.1.2.1
    have hn := hne b c h.1.2.2.2.1
    unfold InterleavedShared
    omega

/-- Historical literal bridging implies the maximal-repeat P2 condition
used by the complete-spectrum uniqueness theorem. -/
theorem historical_implies_P2 (S : Genome α) (L : ℕ)
    (W : Finset (Fin L → α)) (hf : Feasible S L W) (hL : 2 ≤ L) :
    P2 S.len_pos L S.sym := by
  constructor
  · intro e a b c h
    have hh := triple_length_bound S L W hf e a b c
      (IsTripleOccurrence.of_isTripleRepeat h)
    omega
  · intro e f a b c d he hd hi
    by_contra! hn
    rcases strict_interleaved_shared S a b c d hi with hh | hh
    · exact long_repeats_not_interleaved S L W hf e f a b c d he hd
        (by omega) (by omega) hh
    · exact long_repeats_not_interleaved S L W hf e f a b d c he
        (repeat_swap S f.val c d hd) (by omega) (by omega) hh

theorem historical_no_long_triple (S : Genome α) (L : ℕ)
    (W : Finset (Fin L → α)) (hf : Feasible S L W) (hL : 2 ≤ L) :
    ¬ RepeatAdapter.HasLongTripleRepeat S.len_pos S.sym L := by
  rintro ⟨a,b,c,e,hLe,heG,hab,hbc,hac,hagree,hpre,hfol⟩
  have h := BridgingBridge.isTripleRepeat_of_maximalTriple (S:=S)
    (by omega : 1 ≤ e) heG hab hac hbc hagree hpre hfol
  have hh := triple_length_bound S L W hf ⟨e,heG⟩ _ _ _
    (IsTripleOccurrence.of_isTripleRepeat h)
  change e+2 ≤ L at hh
  omega

/-- The same-support, same-length spectrum rigidity endpoint under
historical literal bridging, using the direct multiplicity cap. -/
theorem historical_spectrum_eq {G L : ℕ} (hG : 0 < G) (S D : Fin G → α)
    (W : Finset (Fin L → α)) (hL : 2 ≤ L) (hLG : L ≤ G)
    (hf : Feasible (mkGenome hG S) L W)
    (hsup : support (L:=L) hG D = support (L:=L) hG S) :
    ∀ w : Fin L → α, specCount hG D w = specCount hG S w := by
  have hnode : (genomeNodes (L:=L) hG D) = genomeNodes hG S := by
    have hd : incident (support (L:=L) hG D) = genomeNodes hG D :=
      incident_support_eq_nodes (mkGenome hG D) L
    have hs : incident (support (L:=L) hG S) = genomeNodes hG S :=
      incident_support_eq_nodes (mkGenome hG S) L
    rw [← hd,← hs,hsup]
  apply rigidity_same_spectrum hG S (specCount hG D)
  · intro w
    rw [← hsup]
    unfold support specCount
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.card_pos,Finset.Nonempty,Finset.mem_filter]
  · have hb := truth_balanced (L:=L) hG D
    rw [hnode,hsup] at hb
    exact hb
  · rw [← hsup]
    exact truth_total hG D
  · intro v _
    exact overlap_vertex_count_le_two (mkGenome hG S) L W hf hL hLG v

variable [Fintype α]

/-- Complete-spectrum spelling uniqueness for all historical truths,
including periodic ones, in the restricted same-length model. -/
theorem historical_spectrum_rotation {G L : ℕ} (hG : 0 < G) (S D : Fin G → α)
    (W : Finset (Fin L → α)) (hL : 2 ≤ L)
    (hf : Feasible (mkGenome hG S) L W)
    (hspec : ∀ w : Fin L → α, specCount hG D w = specCount hG S w) :
    PopulationReduction.RotEquiv hG D S := by
  by_cases hp : PopulationReduction.IsPrimitive S
  · exact (SameLength62TieUniqueness.bbTP2Prim_of_94 hL) G hG S
      (historical_implies_P2 (mkGenome hG S) L W hf hL) hp D
      (funext fun w => (hspec w).symm)
  · have hno := historical_no_long_triple (mkGenome hG S) L W hf hL
    rcases RepeatAdapter.primitive_or_minimal_period hG S with hp' | ⟨p,hmin⟩
    · exact False.elim (hp (SameLength62Uniqueness.population_isPrimitive_of_repeatAdapter hG S hp'))
    · have hNwin := RepeatAdapter.periodic_factor_distinct hG S p hL hmin hno
      obtain ⟨hp0,hpG,hGp,hper,hsmall⟩ := hmin
      have hcyc := RepeatAdapter.periodic_cycle_shape (L:=L) hG S p hp0
        (le_of_lt hpG) hper hNwin
      exact (SameLength62TieUniqueness.rotEquiv_iff_isCyclicShift hG).mpr
        (CycleSpellingRotation.isCyclicShift_of_isSimpleCycle_specCount hG hL S D hspec hcyc)

/-- Main historical observed-only corollary: a same-length candidate
whose complete support equals the observed types forces complete
truth support, equal spectra, and rotation equivalence. -/
theorem historical_observed_only_unique {G L : ℕ} (hG : 0 < G)
    (S D : Fin G → α) (W : Finset (Fin L → α))
    (hL : 2 ≤ L) (hLG : L ≤ G) (hf : Feasible (mkGenome hG S) L W)
    (hsub : W ⊆ support hG S) (hD : support hG D = W) :
    W = support hG S ∧
      (∀ w : Fin L → α, specCount hG D w = specCount hG S w) ∧
      PopulationReduction.RotEquiv hG D S := by
  have hW := candidate_forces_complete_support (mkGenome hG S) (mkGenome hG D)
    L W hL hLG hf hsub hD
  have hspec := historical_spectrum_eq hG S D W hL hLG hf (hD.trans hW)
  exact ⟨hW,hspec,historical_spectrum_rotation hG S D W hL hf hspec⟩

#print axioms historical_implies_P2
#print axioms historical_observed_only_unique

end AssemblyP1.HistoricalObservedOnlyUniqueness
