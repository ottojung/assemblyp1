import AssemblyP1.DNAReadModel
import AssemblyP1.BoundedLengthOrbitML

/-!
# Bounded-length DNA maximum likelihood

The estimators range over actual DNA rotation classes, and the probability
space is that of reads sampled from the given circular genome. The
observation-only multinomial factor is retained in the class likelihood.
-/
namespace AssemblyP1.DNABoundedReadModel
open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchStatistics
open DNAReadModel FiniteReadRecovery FiniteReadRecoveryGenome ExactReadLikelihood
open BoundedLengthOrbitML GeometricMAPConsistency LengthPriorMAP IidStreamMeasure
open MeasureTheory Filter
open scoped Classical BigOperators Topology

/-- All circular DNA rotation classes of positive length at most B. -/
abbrev BoundedGenomeClass (B : ℕ) := BoundedOrbit DNA B

/-- The number of circular DNA rotation classes of length at most B. -/
noncomputable def boundedClassCount (B : ℕ) : ℕ :=
  Fintype.card (BoundedGenomeClass B)

/-- The rotation class of a given genome within the length ceiling. -/
def boundedRotationClass (S : DNAGenome) (B : ℕ)
    (h : S.len ≤ B) : BoundedGenomeClass B :=
  match S with
  | ⟨0,hG,_⟩ => (Nat.not_lt_zero _ hG).elim
  | ⟨k+1,_,s⟩ => truthBounded B k (by change k+1≤B at h; omega)
      (fun z => s ⟨z.val,ZMod.val_lt z⟩)

/-- Exact multiset likelihood on a circular DNA rotation class. -/
noncomputable def boundedClassLikelihood {B L n : ℕ}
    (D : BoundedGenomeClass B) (r : DNAReadTuple L n) : ℝ :=
  (multinomialFactor L n r:ℝ) * tupleLikelihood (boundedLaw L B D) n r

theorem class_likelihood_le_iff {B L n : ℕ} (S D : BoundedGenomeClass B)
    (r : DNAReadTuple L n) :
    boundedClassLikelihood S r ≤ boundedClassLikelihood D r ↔
      tupleLikelihood (boundedLaw L B S) n r ≤ tupleLikelihood (boundedLaw L B D) n r := by
  unfold boundedClassLikelihood
  exact mul_le_mul_iff_right₀ (by exact_mod_cast multinomial_factor_positive L n r)

theorem class_likelihood_lt_iff {B L n : ℕ} (S D : BoundedGenomeClass B)
    (r : DNAReadTuple L n) :
    boundedClassLikelihood S r < boundedClassLikelihood D r ↔
      tupleLikelihood (boundedLaw L B S) n r < tupleLikelihood (boundedLaw L B D) n r := by
  rw [lt_iff_not_ge,lt_iff_not_ge,class_likelihood_le_iff]

theorem boundedRotationClass_readLaw (S : DNAGenome) (B L : ℕ)
    (h : S.len ≤ B) :
    boundedLaw L B (boundedRotationClass S B h) = readLaw S L := by
  rcases S with ⟨G,hG,s⟩
  cases G with
  | zero => exact (Nat.not_lt_zero _ hG).elim
  | succ k =>
    unfold boundedRotationClass boundedLaw truthBounded forgetBound
    change orbitLaw L (orbitOf k (fun z => s ⟨z.val,ZMod.val_lt z⟩)) = _
    rw [orbitLaw_mk,finSpelling_of_genome]
    rfl

/-- The exact class likelihood agrees with the ordinary DNA genome
likelihood of every spelling used to represent that class. -/
theorem class_likelihood_of_genome (S : DNAGenome) (B L n : ℕ)
    (h : S.len ≤ B) (r : DNAReadTuple L n) :
    boundedClassLikelihood (boundedRotationClass S B h) r = (readLikelihood S r:ℝ) := by
  unfold boundedClassLikelihood readLikelihood exactMultinomialLikelihood
  push_cast
  rw [boundedRotationClass_readLaw S B L h, iid_cast_eq_tuple]

/-- Maximum likelihood exists at every positive length ceiling. -/
theorem bounded_ml_exists (B L n : ℕ) (hB : 0 < B) (r : DNAReadTuple L n) :
    ∃ M : BoundedGenomeClass B, ∀ D : BoundedGenomeClass B,
      boundedClassLikelihood D r ≤ boundedClassLikelihood M r := by
  obtain ⟨M,hM⟩ := exists_bounded_ML L B 0 n hB (fun _ => (0:DNA)) r
  exact ⟨M,fun D => (class_likelihood_le_iff D M r).2 (hM D)⟩

/-- Error bound over every bounded rotation class, in the actual DNA
uniform-start probability model. -/
theorem bounded_ml_error (S : DNAGenome) (B L n : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hG : S.len ≤ B)
    (hB : B < 2*S.len) :
    probability S L n (fun r => ∃ D : BoundedGenomeClass B,
      D ≠ boundedRotationClass S B hG ∧
      boundedClassLikelihood (boundedRotationClass S B hG) r ≤ boundedClassLikelihood D r) ≤
      ((Fintype.card (BoundedGenomeClass B)-1 : ℕ):ℝ) *
        Real.exp (-(n:ℝ)/(8*(S.len:ℝ)^2*(B:ℝ)^2)) := by
  rw [probability_congr S L n _ (fun r => ∃ D : BoundedGenomeClass B,
    D ≠ boundedRotationClass S B hG ∧
    tupleLikelihood (boundedLaw L B (boundedRotationClass S B hG)) n r ≤
      tupleLikelihood (boundedLaw L B D) n r)]
  · unfold probability
    rw [← boundedRotationClass_readLaw S B L hG]
    rcases S with ⟨G,hpos,s⟩
    cases G with
    | zero => exact (Nat.not_lt_zero _ hpos).elim
    | succ k =>
      let z : ZMod (k+1) → DNA := fun j => s ⟨j.val,ZMod.val_lt j⟩
      have hfin : finSpelling z=s := finSpelling_of_genome s
      have hp : PopulationReduction.IsPrimitive (finSpelling z) := hfin ▸ hS.1
      have hP2 : AssemblyP1.P2 (by omega : 0<k+1) L (finSpelling z) := by
        rw [hfin]; exact hS.2
      have hk : k<B := by change k+1≤B at hG; omega
      have hb := BoundedLengthOrbitML.bounded_ML_error L B k n hL hk hB z hp hP2
      have hc : boundedRotationClass (⟨k+1,hpos,s⟩ : DNAGenome) B hG =
          truthBounded B k hk z := rfl
      rw [hc]
      convert hb using 1
      unfold eventProb
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> rfl
  · intro r
    constructor <;> rintro ⟨D,hd,hl⟩
    · exact ⟨D,hd,(class_likelihood_le_iff _ _ r).1 hl⟩
    · exact ⟨D,hd,(class_likelihood_le_iff _ _ r).2 hl⟩

/-- Almost-sure eventual unique exact ML, as a statement about the actual
genome read stream rather than an independently supplied rotation class. -/
theorem bounded_ml_consistency (S : DNAGenome) (B L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hG : S.len ≤ B)
    (hB : B < 2*S.len) :
    ∀ᵐ x ∂readStream S L, ∃ N, ∀ n ≥ N, ∀ D : BoundedGenomeClass B,
      D ≠ boundedRotationClass S B hG →
      boundedClassLikelihood D (readPrefix n x) <
        boundedClassLikelihood (boundedRotationClass S B hG) (readPrefix n x) := by
  rcases S with ⟨G,hpos,s⟩
  cases G with
  | zero => exact (Nat.not_lt_zero _ hpos).elim
  | succ k =>
    let S : DNAGenome := ⟨k+1,hpos,s⟩
    let z : ZMod (k+1) → DNA := fun j => s ⟨j.val,ZMod.val_lt j⟩
    have hfin : finSpelling z=s := finSpelling_of_genome s
    have hp : PopulationReduction.IsPrimitive (finSpelling z) := hfin ▸ hS.1
    have hP2 : AssemblyP1.P2 (by omega : 0<k+1) L (finSpelling z) := by
      rw [hfin]; exact hS.2
    have hk : k<B := by change k+1≤B at hG; omega
    have hm := ae_bounded_ML_unique L B k hL hk hB z hp hP2
    have hc : boundedRotationClass S B hG=truthBounded B k hk z := rfl
    rw [← hc] at hm
    have hstream {p q : DNARead L → ℝ} (hp : IsPmf p) (hq : IsPmf q)
        (he : p=q) : streamMeasure p hp=streamMeasure q hq := by subst q; rfl
    have hμ : streamMeasure (boundedLaw L B (boundedRotationClass S B hG))
        (boundedLaw_isPmf L B _) = readStream S L :=
      hstream _ _ (boundedRotationClass_readLaw S B L hG)
    rw [hμ] at hm
    filter_upwards [hm] with x hx
    obtain ⟨N,hN⟩ := hx
    exact ⟨N,fun n hn D hd => (class_likelihood_lt_iff _ _ _).2 (hN n hn D hd)⟩

#print axioms bounded_ml_exists
#print axioms bounded_ml_error
#print axioms bounded_ml_consistency
end AssemblyP1.DNABoundedReadModel
