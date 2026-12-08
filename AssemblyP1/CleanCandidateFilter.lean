import AssemblyP1.CleanFilterSelection

/-! The actual support-dependent filter, independent of true genome length.
Representatives are chosen by a single map of the support; the structural
proof of their existence and computation is external to these definitions. -/
namespace AssemblyP1.CleanCandidateFilter
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanGenomeFilter CleanGenomeSelection CleanCandidateKeys
open GenomeSpectrumFibre CleanGenomeSeparation
open scoped Classical BigOperators

abbrev RepFamily (L : ℕ) := Finset (DNARead L) → Finset (DNARead L)
abbrev RepMap (L : ℕ) := Finset (DNARead L) → DNARead L → DNARead L

noncomputable def minimum {W : Type*} (R : Finset W) (x : W → ℝ) : ℝ :=
  if h : R.Nonempty then (R.image x).min' (h.image x) else 0

theorem minimum_spec {W : Type*} (R : Finset W) (x : W → ℝ) (hR : R.Nonempty) :
    IsMinimum R x (minimum R x) := by
  classical
  unfold minimum
  rw [dite_eq_left hR]
  constructor
  · exact Finset.mem_image.mp (Finset.min'_mem (R.image x) (hR.image x))
  · intro w hw
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨w,hw,rfl⟩)

noncomputable def keep (L : ℕ) (R : RepFamily L) (x : DNARead L → ℝ)
    (u : DNARead L) (D : DNAGenome) : Prop :=
  L≤D.len ∧ 0<readCount D L u ∧
  Passes D L (R (supportEdges D L)) x (minimum (R (supportEdges D L)) x)

noncomputable def retain (L : ℕ) (R : RepFamily L) (x : DNARead L → ℝ)
    (u : DNARead L) (C : Finset DNAGenome) : Finset DNAGenome :=
  C.filter (keep L R x u)

theorem rotation_counts (S D : DNAGenome) (L : ℕ) (h : IsRotation D S) :
    readCount D L=readCount S L :=
  (KnownLengthIdentifiability.law_eq_iff_count_eq S D L h.1).mp (rotation_law S D L h)

theorem rotation_support (S D : DNAGenome) (L : ℕ) (h : IsRotation D S) :
    supportEdges D L=supportEdges S L := by
  ext w
  rw [mem_supportEdges,mem_supportEdges,rotation_counts S D L h]

theorem rotation_passes (S D : DNAGenome) (L : ℕ) (h : IsRotation D S)
    (R : Finset (DNARead L)) (x : DNARead L → ℝ) (m : ℝ) :
    Passes D L R x m ↔ Passes S L R x m := by
  unfold Passes
  rw [rotation_law S D L h,h.1]

/-- If a generator contains the truth modulo rotation, the data-derived
frequency filter preserves it on the representative accuracy event. -/
theorem true_retained (S T : DNAGenome) (L : ℕ)
    (hL : L≤S.len) (hrot : IsRotation T S) (u : DNARead L)
    (hu : 0<readCount S L u) (C : Finset DNAGenome) (hT : T∈C)
    (R : RepFamily L) (x : DNARead L → ℝ)
    (hR : R (supportEdges S L)⊆supportEdges S L)
    (hunit : ∃ w∈R (supportEdges S L),readCount S L w=1)
    (hacc : Accurate S L (R (supportEdges S L)) x) :
    T∈retain L R x u C := by
  classical
  have hnon : (R (supportEdges S L)).Nonempty := by
    obtain ⟨w,hw,_⟩ := hunit
    exact ⟨w,hw⟩
  have hp := truth_passes S L (R (supportEdges S L)) x
    (minimum (R (supportEdges S L)) x) hR hunit (minimum_spec _ _ hnon) hacc
  apply Finset.mem_filter.mpr
  refine ⟨hT,?_⟩
  unfold keep
  rw [hrot.1,rotation_counts S T L hrot,rotation_support S T L hrot]
  exact ⟨hL,hu,(rotation_passes S T L hrot _ _ _).mpr hp⟩

/-- Every passing large-generator candidate is bounded in length if its
support is the true support. The other generator has an explicit cap. -/
theorem retained_length_cap (S : DNAGenome) (L : ℕ) (Cnear Clarge : Finset DNAGenome)
    (u : DNARead L) (R : RepFamily L) (x : DNARead L → ℝ)
    (hnear : ∀ D∈Cnear,D.len≤2*S.len)
    (hlarge : ∀ D∈Clarge,supportEdges D L=supportEdges S L)
    (hR : R (supportEdges S L)⊆supportEdges S L)
    (hunit : ∃ w∈R (supportEdges S L),readCount S L w=1)
    (hacc : Accurate S L (R (supportEdges S L)) x) :
    ∀ D∈retain L R x u (Cnear∪Clarge),L≤D.len ∧ D.len≤2*S.len := by
  classical
  have hnon : (R (supportEdges S L)).Nonempty := by
    obtain ⟨w,hw,_⟩ := hunit
    exact ⟨w,hw⟩
  have hmin := minimum_spec (R (supportEdges S L)) x hnon
  obtain ⟨hmlo,hmhi⟩ := minimum_accuracy S L _ x _ hR hunit hmin hacc
  have hg : (0:ℝ)<S.len := by exact_mod_cast S.len_pos
  intro D hD
  obtain ⟨hmem,hkeep⟩ := Finset.mem_filter.mp hD
  refine ⟨hkeep.1,?_⟩
  rcases Finset.mem_union.mp hmem with hD|hD
  · exact hnear D hD
  · have hpass := hkeep.2.2
    rw [hlarge D hD] at hpass
    have hh := (CleanFrequencyFilter.passing_length S.len D.len _ hg hmlo hmhi
      hpass.2.1 hpass.2.2.1).2
    have h' : (D.len:ℝ)≤2*(S.len:ℝ) := by linarith
    exact_mod_cast h'

#print axioms minimum_spec
#print axioms true_retained
#print axioms retained_length_cap
end AssemblyP1.CleanCandidateFilter
