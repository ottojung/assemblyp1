import AssemblyP1.ResearchStatistics
import AssemblyP1.PrimitiveP2LinearSeparation
import AssemblyP1.FiniteReadRecoveryP2Complete

/-!
# Genome-level statistical recovery statements

The failure event quantifies over actual competitors, not over auxiliary
laws. Ties against a nonrotational genome count as failures.
-/
namespace AssemblyP1.ResearchRecovery
open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchStatistics
open ExactReadLikelihood FiniteReadRecovery FiniteReadRecoveryGenome
open MeasureTheory Filter IidStreamMeasure
open scoped Classical BigOperators Topology

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Some candidate in the supplied finite collection ties or beats the truth.
For recovery modulo rotation use a collection of nonrotational alternatives. -/
def CandidateError (S : Genome α) (C : Finset (Genome α)) (L n : ℕ)
    (r : ReadTuple α L n) : Prop :=
  ∃ D ∈ C, exactMultinomialLikelihood S L n r ≤ exactMultinomialLikelihood D L n r

/-- Failure in the entire primitive-P2 class, of arbitrary genome length. -/
def PrimitiveP2Error (S : Genome α) (L n : ℕ) (r : ReadTuple α L n) : Prop :=
  ∃ D : Genome α, PrimitiveP2 D L ∧ ¬ IsRotation D S ∧
    exactMultinomialLikelihood S L n r ≤ exactMultinomialLikelihood D L n r

theorem candidate_error_iff (S : Genome α) (C : Finset (Genome α)) (L n : ℕ)
    (r : ReadTuple α L n) :
    CandidateError S C L n r ↔ wrongEvent (readLaw S L) (readLawFamily C L) n r := by
  constructor
  · rintro ⟨D,hD,hscore⟩
    refine ⟨readLaw D L,Finset.mem_image.mpr ⟨D,hD,rfl⟩,?_⟩
    exact (exact_le_iff_tuple_le S D L n r).mp hscore
  · rintro ⟨q,hq,hscore⟩
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨D,hD,(exact_le_iff_tuple_le S D L n r).mpr hscore⟩

theorem candidate_probability_eq (S : Genome α) (C : Finset (Genome α)) (L n : ℕ) :
    probability S L n (CandidateError S C L n) =
      eventProb (circularReadPMF S L) n
        (wrongEvent (circularReadPMF S L) (readLawFamily C L) n) := by
  rw [probability_congr S L n _ _ (candidate_error_iff S C L n)]
  exact probability_eq_eventProb S L n _

/-- Exact finite-read error probability for a finite collection of genomes. -/
theorem finite_family_error_bound (S : Genome α) (C : Finset (Genome α)) (L n : ℕ) :
    probability S L n (CandidateError S C L n) ≤
      ∑ q ∈ readLawFamily C L, hellinger (readLaw S L) q ^ n := by
  rw [candidate_probability_eq]
  exact circular_wrong_le_sum S C L n

/-- A finite identifiable family: no candidate's read law equals the truth's. -/
def IdentifiableAlternatives (S : Genome α) (C : Finset (Genome α)) (L : ℕ) : Prop :=
  ∀ D ∈ C, readLaw S L ≠ readLaw D L

theorem family_laws_distinct (S : Genome α) (C : Finset (Genome α)) (L : ℕ)
    (h : IdentifiableAlternatives S C L) :
    ∀ q ∈ readLawFamily C L, readLaw S L ≠ q := by
  intro q hq
  obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hq
  exact h D hD

/-- Consistency in probability, with identifiability of the actual genomes. -/
theorem finite_family_error_tends_to_zero (S : Genome α) (C : Finset (Genome α))
    (L : ℕ) (h : IdentifiableAlternatives S C L) :
    Tendsto (fun n => probability S L n (CandidateError S C L n)) atTop (𝓝 0) := by
  simp_rw [candidate_probability_eq]
  exact CountableMAPConsistency.finite_ML_error_tendsto_zero _
    (circularReadPMF_isPmf S L) _ (readLawFamily_all_pmf C L) (family_laws_distinct S C L h)

/-- Almost surely, every identifiable alternative is eventually strictly
worse in exact multinomial likelihood, for every subsequent sample size. -/
theorem finite_family_strong_consistency (S : Genome α) (C : Finset (Genome α))
    (L : ℕ) [MeasurableSpace (Fin L → α)] [MeasurableSingletonClass (Fin L → α)]
    (h : IdentifiableAlternatives S C L) :
    ∀ᵐ x ∂streamMeasure (readLaw S L) (circularReadPMF_isPmf S L),
      ∃ N, ∀ n ≥ N, ∀ D ∈ C,
        exactMultinomialLikelihood D L n (readPrefix n x) <
          exactMultinomialLikelihood S L n (readPrefix n x) := by
  filter_upwards [CountableMAPConsistency.ae_finite_ML_consistent _
    (circularReadPMF_isPmf S L) _ (readLawFamily_all_pmf C L)
    (family_laws_distinct S C L h)] with x hx
  obtain ⟨N,hN⟩ := hx
  refine ⟨N,fun n hn D hD => ?_⟩
  have hl := hN n hn (readLaw D L) (Finset.mem_image.mpr ⟨D,hD,rfl⟩)
  exact lt_of_not_ge (fun hh => (not_le_of_gt hl)
    ((exact_le_iff_tuple_le S D L n (readPrefix n x)).mp hh))

/-- The explicit length bound, valid for every primitive-P2 genome. -/
theorem primitive_p2_length_bound (S : Genome α) (L : ℕ) (hL : 2 ≤ L)
    (hS : PrimitiveP2 S L) : S.len ≤ 2 * Fintype.card α ^ (L-1) :=
  PrimitiveP2FiniteClass.primitive_P2_len_le S.len_pos S.sym hL hS.1 hS.2

/-- The bound gives an actual finite family containing precisely all wrong
primitive-P2 alternatives, rather than assuming one in the theorem. -/
noncomputable def primitiveP2Alternatives (S : Genome α) (L : ℕ) : Finset (Genome α) :=
  PrimitiveP2FiniteClass.nonRotationalCandidates L S

theorem mem_primitiveP2Alternatives (S D : Genome α) (L : ℕ) (hL : 2 ≤ L) :
    D ∈ primitiveP2Alternatives S L ↔ PrimitiveP2 D L ∧ ¬ IsRotation D S := by
  unfold primitiveP2Alternatives
  rw [PrimitiveP2FiniteClass.mem_nonRotationalCandidates_iff L hL S D,
    rotation_iff_transport S D]
  rfl

theorem primitive_p2_error_iff (S : Genome α) (L n : ℕ) (hL : 2 ≤ L)
    (r : ReadTuple α L n) :
    PrimitiveP2Error S L n r ↔ CandidateError S (primitiveP2Alternatives S L) L n r := by
  constructor
  · rintro ⟨D,hD,hr,hs⟩
    exact ⟨D,(mem_primitiveP2Alternatives S D L hL).mpr ⟨hD,hr⟩,hs⟩
  · rintro ⟨D,hD,hs⟩
    obtain ⟨hp,hr⟩ := (mem_primitiveP2Alternatives S D L hL).mp hD
    exact ⟨D,hp,hr,hs⟩

theorem primitive_p2_error_probability_eq (S : Genome α) (L n : ℕ) (hL : 2 ≤ L) :
    probability S L n (PrimitiveP2Error S L n) =
      eventProb (circularReadPMF S L) n
        (wrongEvent (circularReadPMF S L)
          (readLawFamily (PrimitiveP2FiniteClass.nonRotationalCandidates L S) L) n) := by
  rw [probability_congr S L n _ _ (primitive_p2_error_iff S L n hL),
    candidate_probability_eq]
  rfl

/-- Direct pairwise separation from structural assumptions, not from an
assumed distinction between the read laws. -/
theorem primitive_p2_linear_gap (S D : Genome α) (L : ℕ) (hL : 2 ≤ L)
    (hS : PrimitiveP2 S L) (hD : PrimitiveP2 D L) (hne : ¬ IsRotation D S) :
    1/(64*(2 * Fintype.card α ^ (L-1) : ℕ)) ≤
      1-hellinger (readLaw S L) (readLaw D L) := by
  have hlaw : readLaw S L ≠ readLaw D L := by
    intro h
    exact hne ((rotation_iff_transport S D).mpr
      (FiniteReadRecoveryP2Complete.equal_laws_imply_rotation_of_primitiveP2
        S D L (by omega) hS.1 hS.2 hD h))
  exact PrimitiveP2LinearSeparation.primitiveP2_linear_gap S D L
    (2 * Fintype.card α ^ (L-1)) hL hS.1 hD.1 hS.2 hD.2
    (primitive_p2_length_bound S L hL hS) (primitive_p2_length_bound D L hL hD) hlaw

/-- Exact uniform recovery over the full primitive-P2 class, including ties.
The coefficient counts distinct competing read laws, not assumed genomes. -/
theorem primitive_p2_linear_error_bound (S : Genome α) (L n : ℕ) (hL : 2 ≤ L)
    (hS : PrimitiveP2 S L) :
    probability S L n (PrimitiveP2Error S L n) ≤
      ((readLawFamily (primitiveP2Alternatives S L) L).card : ℝ) *
        Real.exp (-(n:ℝ)/(64*(PrimitiveP2FiniteClass.maxLen (α:=α) L:ℝ))) := by
  rw [primitive_p2_error_probability_eq S L n hL]
  exact PrimitiveP2LinearSeparation.linear_error_bound L hL S hS.1 hS.2 n

/-- The earlier fourth-power exponential bound, directly on exact genome ML. -/
theorem primitive_p2_uniform_error_bound (S : Genome α) (L n : ℕ) (hL : 2 ≤ L)
    (hS : PrimitiveP2 S L) :
    probability S L n (PrimitiveP2Error S L n) ≤
      ((readLawFamily (primitiveP2Alternatives S L) L).card : ℝ) *
        Real.exp (-(n:ℝ)/(8*(PrimitiveP2FiniteClass.maxLen (α:=α) L:ℝ)^4)) := by
  rw [primitive_p2_error_probability_eq S L n hL]
  exact PrimitiveP2UniformSeparation.primitiveP2_exponential_error_bound L hL S hS.1 hS.2 n

/-- Explicit confidence at the original fourth-power threshold. -/
theorem primitive_p2_uniform_confidence (S : Genome α) (L n : ℕ) (hL : 2 ≤ L)
    (hS : PrimitiveP2 S L) (δ : ℝ) (hδ : 0 < δ)
    (hn : 8*(PrimitiveP2FiniteClass.maxLen (α:=α) L:ℝ)^4 *
      Real.log (((readLawFamily (primitiveP2Alternatives S L) L).card:ℝ)/δ) ≤ n) :
    probability S L n (PrimitiveP2Error S L n) ≤ δ := by
  rw [primitive_p2_error_probability_eq S L n hL]
  exact PrimitiveP2UniformSeparation.primitiveP2_ML_confidence_explicit L hL S hS.1 hS.2 δ hδ n hn

/-- Explicit sample size achieving the requested error tolerance. -/
theorem primitive_p2_linear_confidence (S : Genome α) (L n : ℕ) (hL : 2 ≤ L)
    (hS : PrimitiveP2 S L) (δ : ℝ) (hδ : 0 < δ)
    (hn : 64*(PrimitiveP2FiniteClass.maxLen (α:=α) L:ℝ) *
      Real.log (((readLawFamily (primitiveP2Alternatives S L) L).card:ℝ)/δ) ≤ n) :
    probability S L n (PrimitiveP2Error S L n) ≤ δ := by
  rw [primitive_p2_error_probability_eq S L n hL]
  exact PrimitiveP2LinearSeparation.linear_confidence_bound L hL S hS.1 hS.2 δ hδ n hn

/-- For any confidence, all sufficiently large read counts recover the
truth against every primitive-P2 nonrotational genome, regardless of length. -/
theorem primitive_p2_recovery (S : Genome α) (L : ℕ) (hL : 2 ≤ L)
    (hS : PrimitiveP2 S L) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, probability S L n (PrimitiveP2Error S L n) ≤ δ := by
  obtain ⟨N,hN⟩ := PrimitiveP2FiniteClass.all_primitiveP2_ML_confidence
    L hL S hS.1 hS.2 δ hδ
  exact ⟨N,fun n hn => (primitive_p2_error_probability_eq S L n hL).trans_le (hN n hn)⟩

/-- Ordered log likelihood of the first n observed reads (requires that the
candidate gives positive mass to those reads when used as a real log score). -/
noncomputable def orderedLogLikelihood (D : Genome α) (L n : ℕ)
    (x : ℕ → Fin L → α) : ℝ :=
  ∑ i ∈ Finset.range n, Real.log (readLaw D L (x i))

/-- Sublinear log regret for actual sample-dependent genomes implies
almost-sure convergence of their actual read laws, with no length bound. -/
theorem approximate_genome_read_law_consistency (S : Genome α) (L : ℕ)
    [MeasurableSpace (Fin L → α)] [MeasurableSingletonClass (Fin L → α)]
    (D : ℕ → (ℕ → Fin L → α) → Genome α) (ε : ℕ → (ℕ → Fin L → α) → ℝ)
    (h : ∀ᵐ x ∂streamMeasure (readLaw S L) (circularReadPMF_isPmf S L),
      (∀ n i, i < n+1 → 0 < readLaw (D n x) L (x i)) ∧
      Tendsto (fun n => ε n x / (n+1:ℝ)) atTop (𝓝 0) ∧
      ∀ n, orderedLogLikelihood S L (n+1) x -
        orderedLogLikelihood (D n x) L (n+1) x ≤ ε n x) :
    ∀ᵐ x ∂streamMeasure (readLaw S L) (circularReadPMF_isPmf S L),
      Tendsto (fun n => ∑ w, |readLaw (D n x) L w - readLaw S L w|) atTop (𝓝 0) := by
  apply ConceptualIidLaw.ae_log_regret_consistency (readLaw S L)
    (circularReadPMF_isPmf S L) (fun n x => readLaw (D n x) L) ε
  filter_upwards [h] with x hx
  obtain ⟨hpos,hε,hr⟩ := hx
  refine ⟨fun n => circularReadPMF_isPmf (D n x) L,?_,hε,hr⟩
  intro n w hw
  by_contra! hbad
  have hzero : ConceptualIidLaw.freq (n+1) x w = 0 := by
    unfold ConceptualIidLaw.freq
    apply div_eq_zero_iff.mpr
    left
    apply Finset.sum_eq_zero
    intro i hi
    have hn : x i ≠ w := by
      intro he
      have hh := hpos n i (Finset.mem_range.mp hi)
      rw [he] at hh
      linarith
    simp [hn]
  linarith

#print axioms finite_family_error_bound
#print axioms finite_family_strong_consistency
#print axioms primitive_p2_recovery
#print axioms primitive_p2_linear_error_bound
#print axioms primitive_p2_linear_gap
#print axioms approximate_genome_read_law_consistency
end AssemblyP1.ResearchRecovery
