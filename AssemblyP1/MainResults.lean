import AssemblyP1.Headlines

/-!
# The Most Likely Genome: main results

The short scientific entry point. Each signature is explicit; proofs invoke
the corresponding authoritative declaration in Headlines.lean. The extended
index and proof library retain their original names and source links.

See docs/open-problem.md for the problem, model and answer.
-/
namespace AssemblyP1.MainResults

open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchStatistics
open ResearchRecovery ResearchOrientedRigidity ExactReadLikelihood
open DNAReadModel DNAMolecules StrandCollapsedIdentifiability DNABoundedReadModel
open FiniteReadRecovery FiniteReadRecoveryGenome OneSidedMomentBound
open GenomeSpectrumFibre SpectrumFibreBurnside
open OrientedRigidity RationalBalancedDensity UnrestrictedRationalFlowMax UnrestrictedFlowSupremum
open Filter MeasureTheory IidStreamMeasure
open scoped Classical BigOperators Topology

/-- The 2016 implication is false for ordinary oriented exact likelihood. -/
theorem original_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood S) :=
  Headlines.original_conjecture_false

/-- It is still false at the correct known length. -/
theorem known_length_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) :=
  Headlines.known_length_conjecture_false

/-- The failure persists for primitive truths and complete observations. -/
theorem primitive_complete_support_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → PopulationReduction.IsPrimitive S.sym →
      R.HistoricallyBridged → R.observed = readSupport S L →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) :=
  Headlines.primitive_complete_support_conjecture_false

/-- Lemma 2.8: the intrinsic structural condition. -/
theorem historical_full_support_iff_p2 (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hLG : L ≤ S.len)
    (hprim : PopulationReduction.IsPrimitive S.sym) :
    HistoricalSharedEndpoint.Feasible S L (readSupport S L) ↔
      PrimitiveP2 S L :=
  Headlines.historical_full_support_iff_p2 S L hL hLG hprim

/-- Theorem 3.1: a fixed truth, four candidate universes. -/
theorem historical_bridgeable_likelihood_recovery (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hLG : L ≤ S.len)
    (hprim : PopulationReduction.IsPrimitive S.sym)
    (hbridge : HistoricalSharedEndpoint.Feasible S L (readSupport S L)) :
    (∀ n : ℕ, probability S L n (fun r => ¬ BridgingEvent S L n r) ≤
      (S.len:ℝ)*(1-1/(S.len:ℝ))^n) ∧
    (∀ n : ℕ, 0 < n →
      probability S L n (fun r => BridgingEvent S L n r ∧
        ∃ D : DNAGenome, D.len = S.len ∧ ¬ IsRotation D S ∧
          readLikelihood S r ≤ readLikelihood D r) ≤
        (n+1:ℝ)^(readSupport S L).card * Real.exp (-(n:ℝ)/(S.len:ℝ))) ∧
    (∀ (B : ℕ) (hG : S.len ≤ B), B < 2*S.len →
      (∀ (n : ℕ) (r : DNAReadTuple L n), ∃ M : BoundedGenomeClass B,
        ∀ D : BoundedGenomeClass B,
          boundedClassLikelihood D r ≤ boundedClassLikelihood M r) ∧
      (∀ n : ℕ, probability S L n (fun r => ∃ D : BoundedGenomeClass B,
        D ≠ boundedRotationClass S B hG ∧
        boundedClassLikelihood (boundedRotationClass S B hG) r ≤
          boundedClassLikelihood D r) ≤
        ((boundedClassCount B-1:ℕ):ℝ) *
          Real.exp (-(n:ℝ)/(8*(S.len:ℝ)^2*(B:ℝ)^2))) ∧
      (∀ᵐ x ∂readStream S L, ∃ N, ∀ n ≥ N, ∀ D : BoundedGenomeClass B,
        D ≠ boundedRotationClass S B hG →
        boundedClassLikelihood D (readPrefix n x) <
          boundedClassLikelihood (boundedRotationClass S B hG) (readPrefix n x))) ∧
    (Tendsto (fun n => probability S L n (fun r =>
      ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r)) atTop
      (𝓝 (if Function.Injective (S.window (L-1)) then (1:ℝ) else 0))) ∧
    (¬ Function.Injective (S.window (L-1)) → Tendsto (fun n => probability S L n (fun r =>
      BridgingEvent S L n r ∧ ¬ (∀ D : DNAGenome,
        readLikelihood D r ≤ readLikelihood S r))) atTop (𝓝 1)) ∧
    (∀ β : ℝ, 0 < β → β < geometricPriorLimit →
      (∀ (n : ℕ) (r : DNAReadTuple L n),
        0 < ∑' D : GenomeClass, geometricScore β r D →
        ∃ M : GenomeClass, 0 < geometricScore β r M ∧
          ∀ D : GenomeClass, geometricPosterior β r D ≤ geometricPosterior β r M) ∧
      (∀ᵐ x ∂readStream S L,
        (∀ n, 0 < ∑' D : GenomeClass, geometricScore β (readPrefix n x) D) ∧
        ∃ N : ℕ, ∀ n ≥ N, ∀ D : GenomeClass, D ≠ rotationClass S →
          geometricPosterior β (readPrefix n x) D <
            geometricPosterior β (readPrefix n x) (rotationClass S))) :=
  Headlines.historical_bridgeable_likelihood_recovery S L hL hLG hprim hbridge

/-- The observed-only known-length recovery corollary. -/
theorem observed_only_recovery
    (S D : DNAGenome) (L n : ℕ) (R : ReadSample S L n)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hn : 0 < n)
    (hbridge : R.HistoricallyBridged)
    (hlen : D.len = S.len) (hsupport : readSupport D L = R.observed) :
    R.observed = readSupport S L ∧
    (∀ w, readCount D L w = readCount S L w) ∧ IsRotation D S :=
  Headlines.observed_only_recovery S D L n R hL hLG hn hbridge hlen hsupport

/-- The balanced-law supremum. -/
theorem unrestricted_likelihood_supremum (S : DNAGenome) (L n : ℕ)
    (hL : 2 ≤ L) (R : ReadSample S L n) :
    ∃ p : DNARead L → ℝ, RealBalancedLaw L p ∧
      (∀ q : DNARead L → ℝ, RealBalancedLaw L q →
        (∏ i, q (R.reads i)) ≤ ∏ i, p (R.reads i)) ∧
      0 < (∏ i, p (R.reads i)) ∧
      IsLUB (Set.range fun D : DNAGenome => (R.likelihood D : ℝ))
        ((multinomialFactor L n R.reads : ℝ) * ∏ i, p (R.reads i)) :=
  Headlines.unrestricted_likelihood_supremum S L n hL R

/-- The exact attainment criterion. -/
theorem unrestricted_ml_attainment_iff (S : DNAGenome) (L n : ℕ)
    (hL : 2 ≤ L) (R : ReadSample S L n) :
    (∃ M : DNAGenome, ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood M) ↔
    (∃ q : DNARead L → ℚ, BalancedLaw L q ∧
      (∀ p : DNARead L → ℝ, RealBalancedLaw L p →
        (∏ i, p (R.reads i)) ≤ ∏ i, (q (R.reads i):ℝ)) ∧
      PopulationReduction.WeakConn winPrefix winSuffix
        (Finset.univ.filter fun w => 0 < q w)) :=
  Headlines.unrestricted_ml_attainment_iff S L n hL R

/-- The finite-sample potential certificate. -/
theorem unrestricted_ml_potential_iff (S : DNAGenome) (L n : ℕ)
    (hL : 2 ≤ L) (r : DNAReadTuple L n) :
    (∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) ↔
      (∀ w, 0 < observedCount r w → 0 < readMass S L w) ∧
      ∃ φ : DNARead (L-1) → ℚ,
        (∀ w, 0 < readMass S L w →
          φ (winSuffix w) - φ (winPrefix w) =
            (n:ℚ) - (observedCount r w:ℚ) / readMass S L w) ∧
        (∀ w, readMass S L w = 0 →
          φ (winSuffix w) - φ (winPrefix w) ≤ n) :=
  Headlines.unrestricted_ml_potential_iff S L n hL r

end AssemblyP1.MainResults
