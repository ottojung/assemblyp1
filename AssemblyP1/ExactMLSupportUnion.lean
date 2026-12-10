import AssemblyP1.ExactMLFiniteRisk
import AssemblyP1.KnownLengthIdentifiability
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-! Exact finite-sample strict ML error for clean unit-spectrum genomes. -/
namespace AssemblyP1.ExactMLSupportUnion

open FiniteReadRecovery ExactMLFiniteRisk Finset
open scoped BigOperators Classical

variable {W I : Type*} [Fintype W]

/-- The full finite inclusion-exclusion identity for iid support events. -/
theorem all_in_union_probability (p : W → ℝ) (s : Finset I) (A : I → W → Prop)
    (n : ℕ) :
    eventProb p n (fun r => ∃ j ∈ s, ∀ i, A j (r i)) =
      ∑ J : s.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (J.val.card + 1) •
          (∑ w : W, if ∀ j ∈ J.val, A j w then p w else 0)^n := by
  classical
  let B : I → Finset (Fin n → W) := fun j =>
    univ.filter (fun r => ∀ i, A j (r i))
  have he : univ.filter (fun r : Fin n → W => ∃ j ∈ s, ∀ i, A j (r i)) =
      s.biUnion B := by
    ext r
    simp [B]
  unfold eventProb
  rw [← Finset.sum_filter, he, Finset.inclusion_exclusion_sum_biUnion]
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  have hj : J.val.inf' (Finset.mem_filter.mp J.property).2 B =
      univ.filter (fun r : Fin n → W => ∀ i, ∀ j ∈ J.val, A j (r i)) := by
    ext r
    simp only [Finset.mem_inf', B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i j hj => h j hj i, fun h j hj i => h i j hj⟩
  rw [hj, Finset.sum_filter]
  convert all_in_probability p (fun w => ∀ j ∈ J.val, A j w) n using 1
  · unfold eventProb
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : ∀ i : Fin n, ∀ j ∈ J.val, A j (r i) <;> simp [h]
  · congr 1
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : ∀ j ∈ J.val, A j w <;> simp [h]

/-- Exact strict-ML failure over all supplied competing distributions, under
the supportwise domination hypothesis satisfied by unit-count clean truths. -/
theorem family_support_exact (p : W → ℝ) (C : Finset (W → ℝ)) (n : ℕ)
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ q ∈ C, ∀ w, 0 ≤ q w)
    (hdom : ∀ q ∈ C, ∀ w, 0 < p w → 0 < q w → p w ≤ q w) :
    eventProb p n (wrongEvent p C n) =
      ∑ J : C.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (J.val.card + 1) •
          (∑ w : W, if ∀ q ∈ J.val, 0 < q w then p w else 0)^n := by
  classical
  rw [family_support_probability p C n hp hq hdom]
  exact all_in_union_probability p C (fun q w => 0 < q w) n

/-- Common-support mass under the true law, including support mismatch. -/
noncomputable def overlapMass (p q : W → ℝ) : ℝ :=
  ∑ w : W, if 0 < q w then p w else 0

/-- In the support-dominant case, maximum and sum of the exact pairwise
probabilities give two-sided finite-n bounds with the same exponential base. -/
theorem family_support_bounds (p : W → ℝ) (C : Finset (W → ℝ)) (n : ℕ)
    (hp : IsPmf p) (hq : ∀ q ∈ C, IsPmf q)
    (hdom : ∀ q ∈ C, ∀ w, 0 < p w → 0 < q w → p w ≤ q w)
    (q₀ : W → ℝ) (hm : q₀ ∈ C)
    (hmax : ∀ q ∈ C, overlapMass p q ≤ overlapMass p q₀) :
    overlapMass p q₀ ^ n ≤ eventProb p n (wrongEvent p C n) ∧
    eventProb p n (wrongEvent p C n) ≤ (C.card : ℝ) * overlapMass p q₀ ^ n := by
  have hex (q : W → ℝ) (hqmem : q ∈ C) :
      eventProb p n (fun r => tupleLikelihood p n r ≤ tupleLikelihood q n r) =
        overlapMass p q ^ n :=
    pairwise_support_probability p q n hp.1 (hq q hqmem).1 (hdom q hqmem)
  constructor
  · rw [← hex q₀ hm]
    exact positive_event_mono p n _ _ hp.1 (fun r _ hr => ⟨q₀,hm,hr⟩)
  · apply (eventProb_wrong_le_sum p C n hp).trans
    calc
      _ = ∑ q ∈ C, overlapMass p q ^ n := sum_congr rfl hex
      _ ≤ ∑ _q ∈ C, overlapMass p q₀ ^ n := by
        apply sum_le_sum
        intro q hmem
        apply pow_le_pow_left₀ _ (hmax q hmem)
        unfold overlapMass
        exact sum_nonneg (fun w _ => by split_ifs <;> simp [hp.1 w])
      _ = _ := by simp [nsmul_eq_mul]

section DNA

open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchStatistics
open FiniteReadRecoveryGenome ExactReadLikelihood

/-- In the actual clean iid experiment, when all L-windows of the truth
are distinct, strict ML failure is exactly the union of support events of
all wrong same-length genomes. The candidate set excludes rotations. -/
theorem clean_known_length_support (S : DNAGenome) (L n : ℕ)
    (hunit : ∀ w : DNARead L,
      (univ.filter (fun i : Fin S.len => S.window L i = w)).card ≤ 1) :
    probability S L n (KnownLengthError S L n) =
      eventProb (readLaw S L) n
        (fun r => ∃ D ∈ KnownLengthIdentifiability.alternatives S,
          ∀ i, 0 < readLaw D L (r i)) := by
  classical
  unfold probability
  apply le_antisymm
  · apply positive_event_mono _ _ _ _ (circularReadPMF_isPmf S L).1
    intro r hpos hr
    obtain ⟨D,hlen,hrot,hscore⟩ := hr
    refine ⟨D,(KnownLengthIdentifiability.mem_alternatives S D).mpr ⟨hlen,hrot⟩,?_⟩
    exact (pairwise_support_iff _ _ n r (circularReadPMF_isPmf S L).1
      (circularReadPMF_isPmf D L).1 (unit_genome_dom S D L hlen hunit) hpos).mp
        ((exact_le_iff_tuple_le S D L n r).mp hscore)
  · apply positive_event_mono _ _ _ _ (circularReadPMF_isPmf S L).1
    intro r hpos hr
    obtain ⟨D,hD,hall⟩ := hr
    obtain ⟨hlen,hrot⟩ := (KnownLengthIdentifiability.mem_alternatives S D).mp hD
    refine ⟨D,hlen,hrot,(exact_le_iff_tuple_le S D L n r).mpr ?_⟩
    exact (pairwise_support_iff _ _ n r (circularReadPMF_isPmf S L).1
      (circularReadPMF_isPmf D L).1 (unit_genome_dom S D L hlen hunit) hpos).mpr hall

/-- Exact finite-n failure probability for all wrong same-length circular
DNA genomes, not a shortlist or an artificial candidate family. -/
theorem clean_known_length_exact (S : DNAGenome) (L n : ℕ)
    (hunit : ∀ w : DNARead L,
      (univ.filter (fun i : Fin S.len => S.window L i = w)).card ≤ 1) :
    probability S L n (KnownLengthError S L n) =
      ∑ J : (KnownLengthIdentifiability.alternatives S).powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (J.val.card + 1) •
          (∑ w : DNARead L, if ∀ D ∈ J.val, 0 < readLaw D L w then
              readLaw S L w else 0)^n := by
  rw [clean_known_length_support S L n hunit]
  exact all_in_union_probability _ _ (fun D w => 0 < readLaw D L w) n

/-- The two-sided matched exponential bounds for an arbitrary identifiable
unit-count truth. A maximizing competitor law is an explicit input. -/
theorem clean_known_length_bounds (S : DNAGenome) (L n : ℕ)
    (hunit : ∀ w : DNARead L,
      (univ.filter (fun i : Fin S.len => S.window L i = w)).card ≤ 1)
    (q₀ : DNARead L → ℝ)
    (hm : q₀ ∈ readLawFamily (KnownLengthIdentifiability.alternatives S) L)
    (hmax : ∀ q ∈ readLawFamily (KnownLengthIdentifiability.alternatives S) L,
      overlapMass (readLaw S L) q ≤ overlapMass (readLaw S L) q₀) :
    overlapMass (readLaw S L) q₀ ^ n ≤ probability S L n (KnownLengthError S L n) ∧
    probability S L n (KnownLengthError S L n) ≤
      ((readLawFamily (KnownLengthIdentifiability.alternatives S) L).card : ℝ) *
        overlapMass (readLaw S L) q₀ ^ n := by
  classical
  have he : ∀ r : Fin n → DNARead L, KnownLengthError S L n r ↔
      ResearchRecovery.CandidateError S (KnownLengthIdentifiability.alternatives S) L n r := by
    intro r
    simp only [KnownLengthError, ResearchRecovery.CandidateError,
      KnownLengthIdentifiability.mem_alternatives]
    aesop
  rw [probability_congr S L n _ _ he, ResearchRecovery.candidate_probability_eq]
  apply family_support_bounds _ _ n (circularReadPMF_isPmf S L)
    (readLawFamily_all_pmf _ L) _ q₀ hm hmax
  intro q hq
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hq
  exact unit_genome_dom S D L ((KnownLengthIdentifiability.mem_alternatives S D).mp hD).1 hunit

end DNA

#print axioms all_in_union_probability
#print axioms family_support_exact
#print axioms family_support_bounds
#print axioms clean_known_length_exact
#print axioms clean_known_length_bounds

end AssemblyP1.ExactMLSupportUnion
