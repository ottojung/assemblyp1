import AssemblyP1.Headlines

/-!
# The Most Likely Genome: main results

ReadSample S L: finite sample, with size stored in R.size.
Population S L: the uniform-start population of the generating truth.
Both have R.likelihood D: finite multiset probability or expected log likelihood,
respectively. The latter allows negative infinity. See PublicReadModel.lean
for ordinary optimization and probability vocabulary; the extended index and
all proofs remain in Headlines.lean and its dependencies.

Start with the paired finite/population answers, then the unified theorem.
All assumptions, candidate universes and quantitative bounds are explicit.
-/
namespace AssemblyP1.MainResults

open SourceFaithfulIs ResearchPopulation
open ResearchQuestions hiding ReadSample
open PublicReadModel
open DNAReadModel DNABoundedReadModel ExactReadLikelihood
open OrientedRigidity RationalBalancedDensity UnrestrictedRationalFlowMax UnrestrictedFlowSupremum
open scoped Classical BigOperators

/-! ## Finite observations -/

/-- The 2016 implication is false for finite observations. -/
theorem finite_version_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → 0 < R.size → R.HistoricallyBridged →
      ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood S) :=
  Headlines.finite_version_false

/-- Knowing the length does not repair the finite conjecture. -/
theorem known_length_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → 0 < R.size → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) :=
  Headlines.known_length_conjecture_false

/-- Even observing every true read type does not repair it. -/
theorem primitive_complete_support_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → 0 < R.size → S.IsPrimitive →
      R.HistoricallyBridged → R.observed = readSupport S L →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) :=
  Headlines.primitive_complete_support_conjecture_false

/-- A positive finite theorem under the additional observed-only restriction. -/
theorem finite_version_true :
    ∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → 0 < R.size → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len → readSupport D L = R.observed →
        R.likelihood D = R.likelihood S ∧ IsRotation D S :=
  Headlines.finite_version_true

/-- More precisely, feasibility forces the complete true support and spectrum. -/
theorem observed_only_recovery
    (S D : DNAGenome) (L : ℕ) (R : ReadSample S L)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hn : 0 < R.size)
    (hbridge : R.HistoricallyBridged)
    (hlen : D.len = S.len) (hsupport : readSupport D L = R.observed) :
    R.observed = readSupport S L ∧
    (∀ w, readCount D L w = readCount S L w) ∧ IsRotation D S :=
  Headlines.observed_only_recovery S D L R hL hLG hn hbridge hlen hsupport

/-- A distinct positive finite result for actual-placement bridging and genuine common graph circuits. -/
theorem oriented_circuit_recovery
    (S D : DNAGenome) (L : ℕ) (R : ReadSample S L) (minimumOverlap : ℕ)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hn : 0 < R.size)
    (hbridge : R.PlacementBridged) (hlen : D.len = S.len)
    (hcandidates : R.CommonOrientedCircuitCandidates D minimumOverlap) :
    (∀ w, readCount D L w = readCount S L w) ∧
    R.likelihood D = R.likelihood S ∧ R.binomialScore D = R.binomialScore S ∧
    IsRotation D S :=
  Headlines.oriented_circuit_recovery S D L R minimumOverlap hL hLG hn hbridge hlen hcandidates

/-! ## Population observations -/

/-- In the population model, the truth always maximizes expected log likelihood. -/
theorem population_version_true :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len →
      ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood S :=
  Headlines.population_version_true

/-- Lemma 2.8: complete-support historical bridging is exactly the primitive P2 structural condition. -/
theorem historical_full_support_iff_p2 (S : DNAGenome) (L : ℕ)
    (R : Population S L) (hL : 2 ≤ L) (hLG : L ≤ S.len)
    (hprim : S.IsPrimitive) :
    R.HistoricallyBridged ↔
      PrimitiveP2 S L :=
  Headlines.historical_full_support_iff_p2 S L R hL hLG hprim

/-- With primitive bridgeable truth and competitors shorter than twice its length, population recovery is unique up to rotation. -/
theorem population_version_unique :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len → S.IsPrimitive → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len < 2*S.len → ¬ IsRotation D S →
        R.likelihood D < R.likelihood S :=
  Headlines.population_version_unique

/-- Population uniqueness also holds in the class of primitive P2 candidates, without a supplied length bound. -/
theorem primitive_p2_population_theorem (S D : DNAGenome) (L : ℕ)
    (R : Population S L)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hD : PrimitiveP2 D L) :
    R.likelihood D ≤ R.likelihood S ∧
    (R.likelihood D = R.likelihood S → IsRotation D S) :=
  Headlines.primitive_p2_population_theorem S D L R hL hS hD

/-! ## Statistical recovery: Theorem 3.1 and its components -/

/-- Theorem 3.1: four length regimes for the same primitive bridgeable truth. -/
theorem historical_bridgeable_likelihood_recovery (S : DNAGenome) (L : ℕ)
    (R : Population S L) (hL : 2 ≤ L) (hLG : L ≤ S.len)
    (hprim : S.IsPrimitive) (hbridge : R.HistoricallyBridged) :
    -- Known length
    (∀ n, R.probability n (fun r => ¬ ObservedBridging S r) ≤
      (S.len:ℝ)*(1-1/(S.len:ℝ))^n) ∧
    (∀ n, 0 < n →
      R.probability n (fun r => ObservedBridging S r ∧ KnownLengthWrongML S r) ≤
        (n+1:ℝ)^R.support.card * Real.exp (-(n:ℝ)/(S.len:ℝ))) ∧
    -- Bounded length
    (∀ B (hG : S.len ≤ B), B < 2*S.len →
      (∀ n (r : DNAReadTuple L n), HasMaximizer (boundedLikelihood B r)) ∧
      (∀ n, R.probability n (fun r => HasWrongCompetitor (boundedLikelihood B r)
        (boundedRotationClass S B hG)) ≤
        ((boundedClassCount B-1:ℕ):ℝ) *
          Real.exp (-(n:ℝ)/(8*(S.len:ℝ)^2*(B:ℝ)^2))) ∧
      R.AlmostSurelyEventually (fun _ r => IsUniqueMaximizer
        (boundedLikelihood B r) (boundedRotationClass S B hG))) ∧
    -- Unrestricted length
    R.ProbabilityTendsTo (fun _ r => IsMaximizer (likelihoodOf r) S)
      (if S.HasDistinctOverlapWindows L then 1 else 0) ∧
    (¬ S.HasDistinctOverlapWindows L →
      R.ProbabilityTendsTo (fun _ r => ObservedBridging S r ∧
        ¬ IsMaximizer (likelihoodOf r) S) 1) ∧
    -- Geometric length prior
    (∀ β : ℝ, 0 < β → β < geometricPriorLimit →
      (∀ n (r : DNAReadTuple L n), PositiveMarginal β r → HasGeometricMAP β r) ∧
      R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
        (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S))) :=
  Headlines.historical_bridgeable_likelihood_recovery S L R hL hLG hprim hbridge

/-- Known length: historical bridging and wrong likelihood rankings. -/
theorem known_length_recovery (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hbridge : R.HistoricallyBridged) :
    (∀ n, R.probability n (fun r => ¬ ObservedBridging S r) ≤
      (S.len:ℝ)*(1-1/(S.len:ℝ))^n) ∧
    (∀ n, 0 < n →
      R.probability n (fun r => ObservedBridging S r ∧ KnownLengthWrongML S r) ≤
        (n+1:ℝ)^R.support.card * Real.exp (-(n:ℝ)/(S.len:ℝ))) :=
  Headlines.known_length_recovery S L R hL hLG hbridge

/-- Bounded length: existence, an explicit error bound and almost-sure recovery. -/
theorem bounded_length_recovery (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hprim : S.IsPrimitive)
    (hbridge : R.HistoricallyBridged)
    (B : ℕ) (hG : S.len ≤ B) (hB : B < 2*S.len) :
    (∀ n (r : DNAReadTuple L n), HasMaximizer (boundedLikelihood B r)) ∧
    (∀ n, R.probability n (fun r => HasWrongCompetitor (boundedLikelihood B r)
      (boundedRotationClass S B hG)) ≤
      ((boundedClassCount B-1:ℕ):ℝ) *
        Real.exp (-(n:ℝ)/(8*(S.len:ℝ)^2*(B:ℝ)^2))) ∧
    R.AlmostSurelyEventually (fun _ r => IsUniqueMaximizer
      (boundedLikelihood B r) (boundedRotationClass S B hG)) :=
  Headlines.bounded_length_recovery S L R hL hLG hprim hbridge B hG hB

/-- Unrestricted length: truth maximality and joint strict failure. -/
theorem unrestricted_length_recovery (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (hprim : S.IsPrimitive) (hbridge : R.HistoricallyBridged) :
    R.ProbabilityTendsTo (fun _ r => IsMaximizer (likelihoodOf r) S)
      (if S.HasDistinctOverlapWindows L then 1 else 0) ∧
    (¬ S.HasDistinctOverlapWindows L →
      R.ProbabilityTendsTo (fun _ r => ObservedBridging S r ∧
        ¬ IsMaximizer (likelihoodOf r) S) 1) :=
  Headlines.unrestricted_length_recovery S L R hL hprim hbridge

/-- Geometric prior: attained MAP and almost-sure eventual unique recovery. -/
theorem geometric_prior_recovery (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hprim : S.IsPrimitive)
    (hbridge : R.HistoricallyBridged)
    (β : ℝ) (hβ : 0 < β) (hm : β < geometricPriorLimit) :
    (∀ n (r : DNAReadTuple L n), PositiveMarginal β r → HasGeometricMAP β r) ∧
    R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
      (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S)) :=
  Headlines.geometric_prior_recovery S L R hL hLG hprim hbridge β hβ hm

/-! ## Unrestricted finite-sample optimization -/

/-- The exact supremum over finite circular genomes equals the balanced-law optimum. -/
theorem unrestricted_likelihood_supremum (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (R : ReadSample S L) :
    ∃ p : DNARead L → ℝ, RealBalancedLaw L p ∧
      (∀ q : DNARead L → ℝ, RealBalancedLaw L q →
        R.orderedLikelihood q ≤ R.orderedLikelihood p) ∧
      0 < R.orderedLikelihood p ∧
      IsLUB (Set.range fun D : DNAGenome => (R.likelihood D : ℝ))
        (R.lawLikelihood p) :=
  Headlines.unrestricted_likelihood_supremum S L hL R

/-- A rational connected balanced-law optimizer characterizes attainment. -/
theorem unrestricted_ml_attainment_iff (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (R : ReadSample S L) :
    HasMaximizer R.likelihood ↔
    (∃ q : DNARead L → ℚ, BalancedLaw L q ∧
      (∀ p : DNARead L → ℝ, RealBalancedLaw L p →
        R.orderedLikelihood p ≤ R.orderedLikelihood (fun w => (q w:ℝ))) ∧
      PopulationReduction.WeakConn winPrefix winSuffix
        (Finset.univ.filter fun w => 0 < q w)) :=
  Headlines.unrestricted_ml_attainment_iff S L hL R

/-- A rational potential characterizes exact finite-sample unrestricted optimality. -/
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

/-- A finite valid sample may have no maximizing finite genome. -/
theorem unrestricted_ml_not_always_attained :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → 0 < R.size → S.IsPrimitive →
      ∃ M : DNAGenome, ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood M) :=
  Headlines.unrestricted_ml_not_always_attained

end AssemblyP1.MainResults
