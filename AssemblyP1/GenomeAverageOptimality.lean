import AssemblyP1.DNABoundedReadModel
import AssemblyP1.NoisyReadModel
import AssemblyP1.FiniteBayesDecision

/-! Finite-sample uniform-prior reconstruction on arbitrary finite nonempty
families of genuine circular DNA rotation classes. The channel at ε = 0
is exactly the error-free read experiment. -/
namespace AssemblyP1.GenomeAverageOptimality

open ResearchQuestions ResearchPopulation ResearchStatistics ExactReadLikelihood DNAReadModel DNABoundedReadModel BoundedLengthOrbitML
open NoisyReadModel FiniteReadRecovery FiniteBayesDecision
open scoped Classical BigOperators

/-- Any finite candidate family, including a known-length family, is a
finite subset of a bounded rotation-class universe. -/
abbrev CandidateFamily (B : ℕ) := Finset (BoundedGenomeClass B)

/-- The class-level iid read law, using the same substitution channel as
the public noisy genome model. -/
noncomputable def classReadLaw {B : ℕ} (ε : ℝ) (L : ℕ)
    (D : BoundedGenomeClass B) : DNARead L → ℝ :=
  transform ε (boundedLaw L B D)

theorem classReadLaw_isPmf {B : ℕ} (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (L : ℕ) (D : BoundedGenomeClass B) :
    IsPmf (classReadLaw ε L D) :=
  transform_isPmf ε h0 h1 _ (boundedLaw_isPmf L B D)

theorem classReadLaw_zero {B : ℕ} (L : ℕ) (D : BoundedGenomeClass B) :
    classReadLaw 0 L D = boundedLaw L B D :=
  transform_zero _

theorem classReadLaw_of_genome (S : DNAGenome) (B L : ℕ) (h : S.len ≤ B)
    (ε : ℝ) :
    classReadLaw ε L (boundedRotationClass S B h) = noisyLaw ε S L := by
  unfold classReadLaw noisyLaw
  rw [boundedRotationClass_readLaw S B L h]

/-- Ordered iid likelihood; the exact multiset likelihood differs by the
positive observation-only multinomial factor. -/
noncomputable def reconstructionLikelihood {B L n : ℕ} (ε : ℝ)
    (D : BoundedGenomeClass B) (r : DNAReadTuple L n) : ℝ :=
  tupleLikelihood (classReadLaw ε L D) n r

/-- Exact likelihood of the multiset of observed reads. -/
noncomputable def classMultinomialLikelihood {B L n : ℕ} (ε : ℝ)
    (D : BoundedGenomeClass B) (r : DNAReadTuple L n) : ℝ :=
  (multinomialFactor L n r : ℝ) * reconstructionLikelihood ε D r

theorem classMultinomialLikelihood_le_iff {B L n : ℕ} (ε : ℝ)
    (D M : BoundedGenomeClass B) (r : DNAReadTuple L n) :
    classMultinomialLikelihood ε D r ≤ classMultinomialLikelihood ε M r ↔
      reconstructionLikelihood ε D r ≤ reconstructionLikelihood ε M r := by
  unfold classMultinomialLikelihood
  exact mul_le_mul_iff_right₀ (by exact_mod_cast multinomial_factor_positive L n r)

theorem classMultinomialLikelihood_zero {B L n : ℕ}
    (D : BoundedGenomeClass B) (r : DNAReadTuple L n) :
    classMultinomialLikelihood 0 D r = boundedClassLikelihood D r := by
  unfold classMultinomialLikelihood reconstructionLikelihood boundedClassLikelihood
  rw [classReadLaw_zero]

theorem classMultinomialLikelihood_of_genome (S : DNAGenome) (B L n : ℕ)
    (h : S.len ≤ B) (ε : ℝ) (r : DNAReadTuple L n) :
    classMultinomialLikelihood ε (boundedRotationClass S B h) r =
      noisyMultinomialLikelihood ε S L n r := by
  unfold classMultinomialLikelihood reconstructionLikelihood noisyMultinomialLikelihood
  rw [classReadLaw_of_genome]

/-- Joint probability of a uniform truth class and the observed tuple. -/
noncomputable def uniformJoint {B : ℕ} (C : CandidateFamily B)
    (ε : ℝ) (L n : ℕ) (D : ↥C) (r : DNAReadTuple L n) : ℝ :=
  (1 / (C.card : ℝ)) * reconstructionLikelihood ε D.val r

/-- Average probability of recovering the truth's rotation class exactly. -/
noncomputable def averageAccuracy {B : ℕ} (C : CandidateFamily B)
    (ε : ℝ) (L n : ℕ) (A : DNAReadTuple L n → ↥C) : ℝ :=
  success (uniformJoint C ε L n) A

/-- The same accuracy for a randomized algorithm with normalized output
probabilities conditional on its input reads. -/
noncomputable def randomizedAverageAccuracy {B : ℕ} (C : CandidateFamily B)
    (ε : ℝ) (L n : ℕ) (A : DNAReadTuple L n → ↥C → ℝ) : ℝ :=
  randomizedSuccess (uniformJoint C ε L n) A

/-- An exact ML decision with arbitrary fixed tie-breaking. -/
noncomputable def maximumLikelihood {B : ℕ} (C : CandidateFamily B)
    (hC : C.Nonempty) (ε : ℝ) (L n : ℕ) : DNAReadTuple L n → ↥C := by
  letI : Nonempty ↥C := hC.to_subtype
  exact chooseMAP (uniformJoint C ε L n)

theorem maximumLikelihood_maximizes {B : ℕ} (C : CandidateFamily B)
    (hC : C.Nonempty) (ε : ℝ) (L n : ℕ)
    (r : DNAReadTuple L n) (D : ↥C) :
    reconstructionLikelihood ε D.val r ≤
      reconstructionLikelihood ε (maximumLikelihood C hC ε L n r).val r := by
  let : Nonempty ↥C := hC.to_subtype
  have hp : 0 < (1 / (C.card : ℝ)) := by
    have hc : 0 < C.card := Finset.card_pos.mpr hC
    positivity
  have hm := chooseMAP_maximizes (uniformJoint C ε L n) r D
  exact (mul_le_mul_iff_right₀ hp).mp hm

/-- Every exact likelihood maximizer is optimal against every deterministic
rule; the canonical ML rule is just one choice of maximizer. -/
theorem anyML_optimal {B : ℕ} (C : CandidateFamily B) (ε : ℝ) (L n : ℕ)
    (M A : DNAReadTuple L n → ↥C)
    (hm : ∀ r (D : ↥C), reconstructionLikelihood ε D.val r ≤
      reconstructionLikelihood ε (M r).val r) :
    averageAccuracy C ε L n A ≤ averageAccuracy C ε L n M := by
  apply pointwise_MAP_optimal
  intro r D
  exact mul_le_mul_of_nonneg_left (hm r D) (by positivity)

/-- Every exact ML decision also dominates all randomized rules. -/
theorem anyML_optimal_randomized {B : ℕ} (C : CandidateFamily B)
    (ε : ℝ) (L n : ℕ) (M : DNAReadTuple L n → ↥C)
    (A : DNAReadTuple L n → ↥C → ℝ)
    (hm : ∀ r (D : ↥C), reconstructionLikelihood ε D.val r ≤
      reconstructionLikelihood ε (M r).val r)
    (hA : ∀ r D, 0 ≤ A r D) (hNorm : ∀ r, ∑ D : ↥C, A r D = 1) :
    randomizedAverageAccuracy C ε L n A ≤ averageAccuracy C ε L n M := by
  apply pointwise_MAP_optimal_randomized _ _ _ _ hA hNorm
  intro r D
  exact mul_le_mul_of_nonneg_left (hm r D) (by positivity)

theorem joint_normalized {B : ℕ} (C : CandidateFamily B) (hC : C.Nonempty)
    (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (L n : ℕ) :
    (∑ D : ↥C, ∑ r : DNAReadTuple L n, uniformJoint C ε L n D r) = 1 := by
  have hc : (C.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr hC)
  have hsum (D : ↥C) :
      (∑ r : DNAReadTuple L n, uniformJoint C ε L n D r) =
        1 / (C.card : ℝ) := by
    unfold uniformJoint reconstructionLikelihood
    rw [← Finset.mul_sum, sum_tupleLikelihood,
      (classReadLaw_isPmf ε h0 h1 L D.val).2, one_pow, mul_one]
  simp_rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  field_simp

theorem joint_nonnegative {B : ℕ} (C : CandidateFamily B)
    (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (L n : ℕ)
    (D : ↥C) (r : DNAReadTuple L n) :
    0 ≤ uniformJoint C ε L n D r := by
  unfold uniformJoint reconstructionLikelihood tupleLikelihood
  exact mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ => (classReadLaw_isPmf ε h0 h1 L D.val).1 (r i))

end AssemblyP1.GenomeAverageOptimality
