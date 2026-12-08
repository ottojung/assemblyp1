import AssemblyP1.CleanSupportRepresentatives
import AssemblyP1.CleanCircularMatcher

/-! The no-junction cycle fallback must be canonical and computable.
Choose the lexicographically least edge, not an arbitrary classical
choice from the support. The existing statistical representative
guarantees are insensitive to this choice on a nonbranching cycle. -/
namespace AssemblyP1.CleanCanonicalRepresentatives
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open GenomeSpectrumFibre CleanAllLengthsStructure CleanSupportRepresentatives
open CleanCircularMatcher
open scoped Classical BigOperators

noncomputable def leastWord (L : ℕ) (E : Finset (DNARead L)) (hE : E.Nonempty) : List DNA :=
  (E.image readWord).min' (hE.image readWord)

theorem leastWord_mem (L : ℕ) (E : Finset (DNARead L)) (hE : E.Nonempty) :
    leastWord L E hE∈E.image readWord :=
  Finset.min'_mem _ _

noncomputable def fallback (L : ℕ) (E : Finset (DNARead L)) : DNARead L :=
  if hE : E.Nonempty then Classical.choose (Finset.mem_image.mp (leastWord_mem L E hE))
  else fun _ => 0

theorem fallback_mem (L : ℕ) (E : Finset (DNARead L)) (hE : E.Nonempty) :
    fallback L E∈E := by
  unfold fallback
  rw [dite_eq_left hE]
  exact (Classical.choose_spec (Finset.mem_image.mp (leastWord_mem L E hE))).1

theorem fallback_word (L : ℕ) (E : Finset (DNARead L)) (hE : E.Nonempty) :
    readWord (fallback L E)=leastWord L E hE := by
  unfold fallback
  rw [dite_eq_left hE]
  exact (Classical.choose_spec (Finset.mem_image.mp (leastWord_mem L E hE))).2

theorem fallback_le (L : ℕ) (E : Finset (DNARead L)) (w : DNARead L) (hw : w∈E) :
    readWord (fallback L E)≤ readWord w := by
  rw [fallback_word L E ⟨w,hw⟩]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨w,hw,rfl⟩)

theorem fallback_unique (L : ℕ) (E : Finset (DNARead L)) (w : DNARead L)
    (hw : w∈E) (hmin : ∀ v∈E,readWord w≤ readWord v) :
    w=fallback L E := by
  apply readWord_injective L
  exact le_antisymm (hmin _ (fallback_mem L E ⟨w,hw⟩)) (fallback_le L E w hw)

noncomputable def family (L : ℕ) (E : Finset (DNARead L)) : Finset (DNARead L) :=
  if supJunctions L E=∅ then E.filter (fun w => w=fallback L E)
  else RepFamily L E

noncomputable def representative (L : ℕ) (E : Finset (DNARead L)) (w : DNARead L) : DNARead L :=
  if supJunctions L E=∅ then fallback L E else RepMap L E w

theorem family_sub (L : ℕ) (E : Finset (DNARead L)) : family L E⊆E := by
  unfold family
  split
  · exact Finset.filter_subset _ _
  · exact RepFamily_sub L E

theorem family_empty_junction (L : ℕ) (E : Finset (DNARead L))
    (hJ : supJunctions L E=∅) (hE : E.Nonempty) :
    family L E={fallback L E} := by
  unfold family
  rw [ite_eq_left hJ]
  ext w
  simp only [Finset.mem_filter,Finset.mem_singleton]
  constructor
  · exact And.right
  · intro he
    subst w
    exact ⟨fallback_mem L E hE,rfl⟩

/-- Every edge of a nonbranching realized support has the same count. -/
theorem counts_no_junction (L : ℕ) (D : DNAGenome)
    (hJ : supJunctions L (supportEdges D L)=∅) (w v : DNARead L)
    (hw : w∈supportEdges D L) (hv : v∈supportEdges D L) :
    readCount D L w=readCount D L v := by
  have h1 := (RepMap_cover' L D w hw).2
  have h2 := (RepMap_cover' L D v hv).2
  unfold RepMap at h1 h2
  rw [ite_eq_left hJ] at h1 h2
  exact h1.trans h2.symm

theorem representative_cover (L : ℕ) (D : DNAGenome) (w : DNARead L)
    (hw : w∈supportEdges D L) :
    representative L (supportEdges D L) w∈family L (supportEdges D L) ∧
      readCount D L w=readCount D L (representative L (supportEdges D L) w) := by
  by_cases hJ : supJunctions L (supportEdges D L)=∅
  · have hfb := fallback_mem L (supportEdges D L) ⟨w,hw⟩
    rw [family_empty_junction L _ hJ ⟨w,hw⟩]
    unfold representative
    rw [ite_eq_left hJ]
    exact ⟨Finset.mem_singleton_self _,counts_no_junction L D hJ w _ hw hfb⟩
  · unfold representative family
    rw [ite_eq_right hJ,ite_eq_right hJ]
    exact RepMap_cover' L D w hw

theorem family_sum (L : ℕ) (D : DNAGenome) (hp : D.IsPrimitive)
    (hL : 2≤ L) (hLG : L < D.len) :
    ∑ w∈family L (supportEdges D L),readCount D L w≤4*(D.len-L) := by
  have hbound := RepFamily_sum_le L _ D rfl hp hL hLG
  by_cases hJ : supJunctions L (supportEdges D L)=∅
  · have hcard := CleanJunctionRepresentatives.card_edges_ge D L hp hLG
    have hNe : (supportEdges D L).Nonempty := Finset.card_pos.mp (by omega)
    rw [family_empty_junction L _ hJ hNe,Finset.sum_singleton]
    rw [RepFamily_singleton L _ hJ hNe,Finset.sum_singleton] at hbound
    rw [counts_no_junction L D hJ _ _ (fallback_mem L _ hNe) (supFallback_mem L hNe)]
    exact hbound
  · unfold family
    rw [ite_eq_right hJ]
    exact hbound

theorem family_count_one (L : ℕ) (D : DNAGenome) (hL : 2≤ L)
    (hp : D.IsPrimitive) (hf : spectrumFibreCard D L=1) :
    ∃ w∈family L (supportEdges D L),readCount D L w=1 := by
  apply count_one_rep_of_cover D L hL hp hf
  intro w hw
  have h := representative_cover L D w ((mem_supportEdges D L w).mpr hw)
  exact ⟨_,h.1,h.2.symm⟩

#print axioms fallback_unique
#print axioms representative_cover
#print axioms family_sum
#print axioms family_count_one
end AssemblyP1.CleanCanonicalRepresentatives
