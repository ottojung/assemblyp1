import AssemblyP1.CleanLargeGenerator
import AssemblyP1.PopulationReduction

/-! Indexed Euler count-vector validation and realization.

Everything is indexed by the observed support `C` and by the vertices that
actually occur in it: no enumeration of the full read universe or of the
full vertex universe is performed.  The Euler tour is produced by the
verified Hierholzer loop of `PopulationReduction` and carries exact edge
multiplicities, a closed-trail certificate and a work count.

Links to the mathematical layer:
* `validIndexed_iff` states `ValidIndexed` (plus connectivity) is exactly
  `CleanLargeGenerator.ValidCounts`;
* `IndexedTour` is the named, bounded witness used for the large candidate's
  deferred spelling instead of an anonymous classical choice.
-/

namespace AssemblyP1.CleanIndexedEuler

open Finset SourceFaithfulIs ResearchQuestions
open PopulationReduction OrientedRigidity
open scoped Classical BigOperators

/-! ## Indexed validation -/

/-- Vertices touched by the support. -/
def vertexSet {L : ℕ} (C : Finset (DNARead L)) : Finset (DNARead (L - 1)) :=
  C.image winPrefix ∪ C.image winSuffix

/-- The support is exactly the positive set of the count vector. -/
def SupportExact {L : ℕ} (C : Finset (DNARead L)) (q : DNARead L → ℕ) : Prop :=
  ∀ w, w ∈ C ↔ 0 < q w

/-- Balance checked only at the vertices touched by the support. -/
def BalancedIndexed {L : ℕ} (C : Finset (DNARead L)) (q : DNARead L → ℕ) : Prop :=
  ∀ v ∈ vertexSet C,
    (∑ e ∈ C.filter (fun e => winPrefix e = v), q e) =
    (∑ e ∈ C.filter (fun e => winSuffix e = v), q e)

/-- Indexed counterpart of `ValidCounts`; connectivity is kept as a
proposition over the support. -/
def ValidIndexed (L h : ℕ) (C : Finset (DNARead L)) (q : DNARead L → ℕ) : Prop :=
  0 < h ∧ 2 ≤ L ∧ C.Nonempty ∧ SupportExact C q ∧
    (∑ e ∈ C, q e = h) ∧ BalancedIndexed C q

/-- The dense-universe sum of a count vector equals its support sum. -/
theorem sum_support_eq_sum_univ {L : ℕ} (C : Finset (DNARead L))
    (q : DNARead L → ℕ) (hs : SupportExact C q) :
    ∑ e ∈ C, q e = ∑ e, q e := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  have h0 : ¬ 0 < q e := fun hp => he ((hs e).mpr hp)
  omega

/-- Out-edge sum over the dense universe equals the support-filtered sum. -/
theorem sum_eOut_eq {L : ℕ} (C : Finset (DNARead L)) (q : DNARead L → ℕ)
    (hs : SupportExact C q) (v : DNARead (L - 1)) :
    ∑ e ∈ eOut winPrefix v, q e =
      ∑ e ∈ C.filter (fun e => winPrefix e = v), q e := by
  exact (Finset.sum_subset
    (s₁ := C.filter (fun e => winPrefix e = v)) (s₂ := eOut winPrefix v)
    (by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp he).2⟩)
    (by
      intro e he hne
      have hpos : ¬ 0 < q e := fun hp => hne (Finset.mem_filter.mpr
        ⟨(hs e).mpr hp, (Finset.mem_filter.mp he).2⟩)
      omega)).symm

/-- In-edge sum over the dense universe equals the support-filtered sum. -/
theorem sum_eIn_eq {L : ℕ} (C : Finset (DNARead L)) (q : DNARead L → ℕ)
    (hs : SupportExact C q) (v : DNARead (L - 1)) :
    ∑ e ∈ eIn winSuffix v, q e =
      ∑ e ∈ C.filter (fun e => winSuffix e = v), q e := by
  exact (Finset.sum_subset
    (s₁ := C.filter (fun e => winSuffix e = v)) (s₂ := eIn winSuffix v)
    (by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp he).2⟩)
    (by
      intro e he hne
      have hpos : ¬ 0 < q e := fun hp => hne (Finset.mem_filter.mpr
        ⟨(hs e).mpr hp, (Finset.mem_filter.mp he).2⟩)
      omega)).symm

/-- The indexed validation with connectivity is exactly `ValidCounts`. -/
theorem validIndexed_iff {L h : ℕ} (C : Finset (DNARead L)) (q : DNARead L → ℕ) :
    (ValidIndexed L h C q ∧ WeakConn winPrefix winSuffix C) ↔
      CleanLargeGenerator.ValidCounts L h C q := by
  constructor
  · rintro ⟨⟨hh, hL, hne, hs, htot, hbal⟩, hconn⟩
    refine ⟨hh, hL, hne, hconn, hs, ?_, ?_⟩
    · intro v
      rw [sum_eOut_eq C q hs v, sum_eIn_eq C q hs v]
      by_cases hv : v ∈ vertexSet C
      · exact hbal v hv
      · have h1 : C.filter (fun e => winPrefix e = v) = ∅ := by
          ext e
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨he, hfe⟩
          exact hv (by
            rw [← hfe]
            exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨e, he, rfl⟩))
        have h2 : C.filter (fun e => winSuffix e = v) = ∅ := by
          ext e
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨he, hfe⟩
          exact hv (by
            rw [← hfe]
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, he, rfl⟩))
        rw [h1, h2]
    · rw [← sum_support_eq_sum_univ C q hs, htot]
  · rintro ⟨hh, hL, hne, hconn, hs, hbal, htot⟩
    refine ⟨⟨hh, hL, hne, hs, ?_, ?_⟩, hconn⟩
    · rw [sum_support_eq_sum_univ C q hs]
      exact htot
    · intro v _
      rw [← sum_eOut_eq C q hs v, ← sum_eIn_eq C q hs v]
      exact hbal v

/-! ## Indexed Euler realization -/

/-- A named Euler tour witness for a count vector on a support: closed
trail, exact edge multiplicities, and the support identity. -/
structure IndexedTour (L : ℕ) (C : Finset (DNARead L)) (q : DNARead L → ℕ) where
  tour : List (DNARead L)
  start : Fin (L - 1) → DNA
  closed : TrailEnds winPrefix winSuffix tour start start
  exact : ∀ e, edgeUse tour e = q e
  support_iff : ∀ e, e ∈ C ↔ 0 < q e

/-- The named tour uses exactly `h` edge occurrences. -/
theorem IndexedTour.length_eq {L : ℕ} {C : Finset (DNARead L)} {q : DNARead L → ℕ}
    (IT : IndexedTour L C q) (h : ℕ) (htot : ∑ e ∈ C, q e = h) :
    IT.tour.length = h := by
  rw [length_eq_sum_edgeUse]
  have h1 : ∑ e ∈ Finset.univ, edgeUse IT.tour e = ∑ e ∈ Finset.univ, q e := by
    apply Finset.sum_congr rfl
    intro e _
    exact IT.exact e
  rw [h1, ← sum_support_eq_sum_univ C q IT.support_iff, htot]

/-- Every edge of the tour belongs to the indexed support. -/
theorem IndexedTour.mem_support {L : ℕ} {C : Finset (DNARead L)} {q : DNARead L → ℕ}
    (IT : IndexedTour L C q) {e : DNARead L} (he : e ∈ IT.tour) : e ∈ C := by
  have hpos : 0 < edgeUse IT.tour e := by
    rw [edgeUse, List.countP_eq_length_filter]
    apply List.length_pos_of_mem
    rw [List.mem_filter]
    exact ⟨he, by simp⟩
  rw [IT.exact e] at hpos
  exact (IT.support_iff e).mpr hpos

/-- Work count of the indexed tour: `h` edge occurrences and at most `h`
distinct support types, so `2h` elementary support operations suffice. -/
theorem IndexedTour.work {L : ℕ} {C : Finset (DNARead L)} {q : DNARead L → ℕ}
    (IT : IndexedTour L C q) (h : ℕ) (htot : ∑ e ∈ C, q e = h) :
    IT.tour.length = h ∧ IT.tour.length + C.card ≤ 2 * h := by
  have hlen := IT.length_eq h htot
  have hcard : C.card ≤ h := by
    have h1 : C.card = ∑ e ∈ C, 1 := by simp
    rw [h1, ← htot]
    apply Finset.sum_le_sum
    intro e he
    exact Nat.one_le_iff_ne_zero.mpr ((IT.support_iff e).mp he).ne'
  omega

/-- Existence of the named tour from `ValidCounts`, using the verified
Hierholzer loop on the support only. -/
theorem indexedTour_exists {L h : ℕ} {C : Finset (DNARead L)} {q : DNARead L → ℕ}
    (hv : CleanLargeGenerator.ValidCounts L h C q) :
    ∃ IT : IndexedTour L C q, IT.tour.length = h ∧
      IT.tour.length + C.card ≤ 2 * h := by
  obtain ⟨hh, hL, hne, hconn, hs, hbal, htot⟩ := hv
  obtain ⟨T, s, hclosed, hexact⟩ :=
    eulerian_closed_trail winPrefix winSuffix q hbal C hs hne hconn
  have hsupport : SupportExact C q := hs
  let IT : IndexedTour L C q := ⟨T, s, hclosed, hexact, hs⟩
  have htotC : ∑ e ∈ C, q e = h := by
    rw [sum_support_eq_sum_univ C q hs]
    exact htot
  have hwork := IT.work h htotC
  exact ⟨IT, hwork⟩

#print axioms validIndexed_iff
#print axioms IndexedTour.work
#print axioms indexedTour_exists

end AssemblyP1.CleanIndexedEuler
