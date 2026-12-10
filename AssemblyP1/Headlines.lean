import AssemblyP1.GenomeAverageOptimality
import AssemblyP1.NoisyRecovery
import AssemblyP1.AsymptoticReadModel
import AssemblyP1.ExactMLSupportUnion
import AssemblyP1.StructuralLengthIdentifiability
import AssemblyP1.ExactLengthCriteria
import AssemblyP1.SameLengthPopulationExample
import AssemblyP1.UnbridgeableIdentifiability
import AssemblyP1.PublicReadModel
import AssemblyP1.ResearchAnswers
import AssemblyP1.HistoricalCompleteSupport
import AssemblyP1.ResearchPopulation
import AssemblyP1.ResearchStatistics
import AssemblyP1.ResearchRecovery
import AssemblyP1.ResearchOrientedRigidity
import AssemblyP1.DNARefutations
import AssemblyP1.DNAReadModel
import AssemblyP1.DNAReadNonmonotonicity
import AssemblyP1.StrandCollapsedIdentifiability
import AssemblyP1.DNABoundedReadModel
import AssemblyP1.DNAVariableLengthFamily
import AssemblyP1.OneSidedSupportMismatch
import AssemblyP1.OneSidedRateLimit
import AssemblyP1.BranchingPotentialBox
import AssemblyP1.BranchingArithmetic
import AssemblyP1.GenomeSpectrumFibre
import AssemblyP1.SpectrumBESTWeights
import AssemblyP1.PrimitiveFibreCount
import AssemblyP1.PhysicalFlowML
import AssemblyP1.PhysicalReducedRealization
import AssemblyP1.IrrationalOptimizerWitness
import AssemblyP1.DeBruijnSharpness

/-!
# Extended mathematical theorem index of The Most Likely Genome

For the short publication-facing collection, start with MainResults.lean.
This file preserves the full explicit theorem interface and proof endpoints.

Read the theorem statements themselves: each exposes its quantifiers,
assumptions, candidate domain and conclusion. No concrete witness belongs
to this interface.

Vocabulary:
* DNAGenome is a nonempty circular DNA genome.
* ReadSample S L is nonempty, with R.size reads.
* PossiblyEmptyReadSample S L allows zero reads.
* Population S L is the unique uniform-start read law of S at length L.
* Population.likelihood is expected log likelihood (including negative infinity).
* R.HistoricallyBridged is historical matched-string coverage and
  repeat bridging, including shared endpoints.
* R.PlacementBridged uses the actual sampled starts instead.
* R.likelihood D is exact multinomial likelihood under D.
* readLaw D L is the uniform-start law of oriented reads.
* PrimitiveP2 D L means primitive and satisfying both maximal-repeat bounds.
* IsRotation D S means equality up to circular rotation.
* BoundedGenomeClass B consists of rotation classes of length at most B;
  boundedClassCount B is their number.
* primitiveP2LengthBound L is twice the number of (L-1)-letter DNA words.
* geometricPriorLimit is the normalizability threshold of the length prior.
* spectrumFibreCard counts same-length rotation classes with the given integer
  spectrum; spectrumGcd is the gcd of all read counts; levelWeight counts
  linear spellings at a scaled spectrum divided by their length.
* PrimitiveFibreCount.primitiveLevelCount G c h counts primitive circular
  rotation classes at level h of the gcd-one spectrum ray of c.
* SpectrumBEST.bestWeight c r is the weighted in-arborescence count
  times the product of reduced degree factorials, divided by the product
  of edge multiplicity factorials; rayCapacity scales the gcd-one spectrum.
* RealBalancedLaw L p (respectively BalancedLaw for rational masses) is a
  nonnegative, unit-total law with equal incoming/outgoing mass at every
  length-(L-1) overlap vertex. readMass is the rational uniform-start law.
* WeakConn means connected positive edge support, ignoring direction.
* moment p q t = ∑ w, p w * (q w / p w)^t; optimalMoment is its infimum
  over strictly positive real t (zero base means infinite exponent).

The molecule predicates use the canonical reverse-complement quotient
proved faithful in DNAMolecules.lean. The statistical model uses readStream
for the iid law, readLikelihood for the exact likelihood of an observed
multiset, and GenomeClass for genomes modulo rotation.

These are mathematical vocabulary, not aliases for whole theorem statements.
General-alphabet results and technical lemmas remain in the imported library.
-/

namespace AssemblyP1.Headlines

open SourceFaithfulIs ResearchPopulation ResearchStatistics
open ResearchQuestions
open PublicReadModel NoisyReadModel
open ResearchRecovery ResearchOrientedRigidity ExactReadLikelihood
open DNAReadModel DNAMolecules StrandCollapsedIdentifiability DNABoundedReadModel
open FiniteReadRecovery FiniteReadRecoveryGenome OneSidedMomentBound
open GenomeSpectrumFibre SpectrumFibreBurnside
open Filter MeasureTheory IidStreamMeasure
open GenomeAverageOptimality
open scoped Classical BigOperators Topology

/-! ## Statistical optimality of maximum likelihood reconstruction -/

/-- At every sample size, an exact clean-read ML rule exists and dominates every deterministic reconstruction algorithm under a uniform rotation-class prior. -/
theorem maximum_likelihood_optimal (B L n : ℕ) (C : CandidateFamily B) (hC : C.Nonempty) :
    (∀ r (D : ↥C), boundedClassLikelihood D.val r ≤
      boundedClassLikelihood (maximumLikelihood C hC 0 L n r).val r) ∧
    ∀ A : DNAReadTuple L n → ↥C,
      averageAccuracy C 0 L n A ≤
        averageAccuracy C 0 L n (maximumLikelihood C hC 0 L n) := by
  constructor
  · intro r D
    simpa only [classMultinomialLikelihood_zero] using
      (classMultinomialLikelihood_le_iff 0 D.val
        (maximumLikelihood C hC 0 L n r).val r).2
        (maximumLikelihood_maximizes C hC 0 L n r D)
  · intro A
    exact anyML_optimal C 0 L n _ A
      (maximumLikelihood_maximizes C hC 0 L n)

/-- No randomized clean-read reconstruction algorithm can outperform exact ML on average. -/
theorem maximum_likelihood_optimal_randomized (B L n : ℕ) (C : CandidateFamily B) (hC : C.Nonempty) :
    ∀ A : DNAReadTuple L n → ↥C → ℝ,
      (∀ r D, 0 ≤ A r D) → (∀ r, ∑ D : ↥C, A r D = 1) →
      randomizedAverageAccuracy C 0 L n A ≤
        averageAccuracy C 0 L n (maximumLikelihood C hC 0 L n) := by
  intro A hA hNorm
  exact anyML_optimal_randomized C 0 L n _ A
    (maximumLikelihood_maximizes C hC 0 L n) hA hNorm

/-- For every valid known symmetric substitution rate, exact noisy ML exists and dominates all deterministic reconstruction algorithms under the same prior. -/
theorem noisy_maximum_likelihood_optimal (B L n : ℕ) (C : CandidateFamily B) (hC : C.Nonempty)
    (ε : ℝ) (_h0 : 0 ≤ ε) (_h1 : ε ≤ 1) :
    (∀ r (D : ↥C), classMultinomialLikelihood ε D.val r ≤
      classMultinomialLikelihood ε (maximumLikelihood C hC ε L n r).val r) ∧
    ∀ A : DNAReadTuple L n → ↥C,
      averageAccuracy C ε L n A ≤
        averageAccuracy C ε L n (maximumLikelihood C hC ε L n) := by
  constructor
  · intro r D
    exact (classMultinomialLikelihood_le_iff ε D.val
      (maximumLikelihood C hC ε L n r).val r).2
      (maximumLikelihood_maximizes C hC ε L n r D)
  · intro A
    exact anyML_optimal C ε L n _ A
      (maximumLikelihood_maximizes C hC ε L n)

/-- No randomized reconstruction algorithm using the same noisy reads can exceed exact noisy ML's average accuracy. -/
theorem noisy_maximum_likelihood_optimal_randomized (B L n : ℕ) (C : CandidateFamily B) (hC : C.Nonempty)
    (ε : ℝ) (_h0 : 0 ≤ ε) (_h1 : ε ≤ 1) :
    ∀ A : DNAReadTuple L n → ↥C → ℝ,
      (∀ r D, 0 ≤ A r D) → (∀ r, ∑ D : ↥C, A r D = 1) →
      randomizedAverageAccuracy C ε L n A ≤
        averageAccuracy C ε L n (maximumLikelihood C hC ε L n) := by
  intro A hA hNorm
  exact anyML_optimal_randomized C ε L n _ A
    (maximumLikelihood_maximizes C hC ε L n) hA hNorm

/-! ## Finite-read questions -/

/-- Historical bridging does not guarantee exact maximum likelihood. -/
theorem original_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood S) := by
  intro h
  apply ResearchAnswers.historical_conjecture_false
  intro S L n R hv hb
  exact h S L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb

/-- Finite-sample version of the 2016 question, stated in parallel with
population_version_true. The original declaration name remains available. -/
theorem finite_version_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood S) :=
  original_conjecture_false

/-- Knowing the true genome length does not restore the guarantee. -/
theorem known_length_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) := by
  intro h
  apply ResearchAnswers.historical_known_length_conjecture_false
  intro S L n R hv hb
  exact h S L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb

/-- Observing all true read types still does not restore the guarantee. -/
theorem complete_support_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      R.observed = readSupport S L →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) := by
  intro h
  apply ResearchAnswers.complete_historical_known_length_conjecture_false
  intro S L n R hv hb hs
  exact h S L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb hs

/-- The complete-support refutation persists even for primitive truths,
the structural class of the unified fixed-truth recovery theorem. -/
theorem primitive_complete_support_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → S.IsPrimitive →
      R.HistoricallyBridged → R.observed = readSupport S L →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) := by
  intro h
  obtain ⟨S,D,L,n,R,hL,hLG,hn,hprim,hb,hs,hd,hlt⟩ :=
    HistoricalCompleteSupport.primitive_known_length_failure
  exact (not_le_of_gt hlt) (h S L (ReadSample.ofIndexed R hn) hL hLG hprim hb hs D hd)

/-- Nor does the guarantee hold if some true read types are unobserved. -/
theorem partial_support_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      R.observed ⊂ readSupport S L →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) := by
  intro h
  apply ResearchAnswers.partial_historical_known_length_conjecture_false
  intro S L n R hv hb hs
  exact h S L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb hs

/-- The distinct product-binomial objective also fails at known length. -/
theorem known_length_binomial_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.binomialScore D ≤ R.binomialScore S) := by
  intro h
  apply ResearchAnswers.historical_known_length_binomial_conjecture_false
  intro S L n R hv hb
  exact h S L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb

/-- Requiring both genomes to spell spanning walks in the raw positive-overlap
graph is insufficient. This is not the transitive-reduced graph model. -/
theorem raw_overlap_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      R.RawOverlapCandidate S →
      ∀ D : DNAGenome, D.len = S.len → R.RawOverlapCandidate D →
        R.likelihood D ≤ R.likelihood S) := by
  intro h
  apply ResearchAnswers.historical_raw_overlap_conjecture_false
  intro S L n R hv hb hs
  exact h S L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb hs

/-- Actual-placement bridging does not guarantee exact ML at known length. -/
theorem placement_known_length_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.PlacementBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) := by
  intro h
  apply DNARefutations.Placement.exact_conjecture_false
  intro S L n R hv hb
  exact h S L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb

/-- The fixed-reference binomial objective has no such placement guarantee. -/
theorem placement_binomial_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.PlacementBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.binomialScore D ≤ R.binomialScore S) := by
  intro h
  apply DNARefutations.Placement.binomial_conjecture_false
  intro S L n R hv hb
  exact h S L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb

/-- A single longer competitor defeats a fixed truth under both objectives
for every positive excess sample size, despite complete bridging and
spanning overlap circuits. An exact empirical-law genome attains the
global unrestricted likelihood maximum. -/
theorem infinite_variable_length_failure :
    ∃ (S D : DNAGenome) (L : ℕ), 2 ≤ L ∧ L ≤ S.len ∧ D.len = S.len+1 ∧
      (∀ w, readCount D L w ≤ S.len) ∧
      ∀ M : ℕ, 0 < M → ∃ R : ReadSample S L, R.size = M+S.len ∧
        R.PlacementBridged ∧ R.observed = readSupport S L ∧
        R.RawOverlapCandidate S ∧ R.RawOverlapCandidate D ∧
        R.likelihood S < R.likelihood D ∧ R.binomialScore S < R.binomialScore D ∧
        ∃ E : DNAGenome, E.len = M+S.len ∧ R.RawOverlapCandidate E ∧
          (∀ w, readCount E L w = observedCount R.reads w) ∧
          R.likelihood S < R.likelihood E ∧
          ∀ C : DNAGenome, R.likelihood C ≤ R.likelihood E :=
  by
    obtain ⟨S,D,L,hL,hLG,hd,hc,hfamily⟩ := DNAVariableLengthFamily.infinite_reversal
    refine ⟨S,D,L,hL,hLG,hd,hc,?_⟩
    intro M hM
    obtain ⟨R,hR⟩ := hfamily M hM
    exact ⟨ReadSample.ofIndexed R (by omega),rfl,hR⟩

/-- Historical matched-string and actual-placement bridging are incomparable. -/
theorem bridging_predicates_incomparable :
    (¬ ∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len →
      R.HistoricallyBridged → R.PlacementBridged) ∧
    (¬ ∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len →
      R.PlacementBridged → R.HistoricallyBridged) := by
  constructor
  · intro h
    apply ResearchAnswers.historical_does_not_imply_placement
    intro S L n R hv hb
    exact h S L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb
  · intro h
    apply ResearchAnswers.placement_does_not_imply_historical
    intro S L n R hv hb
    exact h S L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb

/-- A same-length candidate containing exactly the observed read types must
be the truth up to rotation, and all true read types must have been observed. -/
theorem observed_only_recovery
    (S D : DNAGenome) (L : ℕ) (R : ReadSample S L)
    (hL : 2 ≤ L) (hLG : L ≤ S.len)
    (hbridge : R.HistoricallyBridged)
    (hlen : D.len = S.len) (hsupport : readSupport D L = R.observed) :
    R.observed = readSupport S L ∧
    (∀ w, readCount D L w = readCount S L w) ∧ IsRotation D S :=
  ResearchAnswers.historical_observed_only_recovery DNA S L R.size R.indexed
    ⟨hL,hLG,R.size_pos⟩ hbridge D hlen hsupport

/-- Positive finite likelihood theorem: at the known length and with
exactly the observed support, every admissible candidate ties the truth
and is its rotation. This does not assert the class is nonempty. -/
theorem finite_version_true :
    ∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len → readSupport D L = R.observed →
        R.likelihood D = R.likelihood S ∧ IsRotation D S := by
  intro S L R hL hLG hb D hlen hs
  obtain ⟨_,hc,hr⟩ := observed_only_recovery S D L R hL hLG hb hlen hs
  exact ⟨ResearchOrientedRigidity.likelihood_eq_of_spectrum R.indexed D hlen hc |>.1,hr⟩

/-- A connected observed full-overlap graph already forces complete support. -/
theorem historical_connected_support_complete
    (S : DNAGenome) (L : ℕ) (R : ReadSample S L)
    (hL : 2 ≤ L) (hLG : L ≤ S.len)
    (hbridge : R.HistoricallyBridged)
    (hconnected : R.ObservedGraphConnected) :
    R.observed = readSupport S L :=
  ResearchAnswers.historical_connected_support_complete R.indexed
    ⟨hL,hLG,R.size_pos⟩ hbridge hconnected

/-- The positive placement-based result in the source-oriented circuit model.
Both truth and competitor must be genuine candidates of the same graph. -/
theorem oriented_circuit_recovery
    (S D : DNAGenome) (L : ℕ) (R : ReadSample S L) (minimumOverlap : ℕ)
    (hL : 2 ≤ L) (hLG : L ≤ S.len)
    (hbridge : R.PlacementBridged) (hlen : D.len = S.len)
    (hcandidates : R.CommonOrientedCircuitCandidates D minimumOverlap) :
    (∀ w, readCount D L w = readCount S L w) ∧
    R.likelihood D = R.likelihood S ∧ R.binomialScore D = R.binomialScore S ∧
    IsRotation D S :=
  ResearchOrientedRigidity.placement_circuit_recovery S L R.size R.indexed
    ⟨hL,hLG,R.size_pos⟩ hbridge D minimumOverlap hlen hcandidates

/-! ## Reverse-complement molecule observations -/

/-- Even requiring both same-length genomes to be genuine reduced-graph
circuits and to contain every observed molecule with its multiplicity does
not give an exact-ML guarantee. The DNA molecule model is fixed. -/
theorem molecule_per_occurrence_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      D.len = S.len →
      R.MoleculeCircuitCandidate S → R.MoleculeCircuitCandidate D →
      R.PerOccurrenceFeasible S → R.PerOccurrenceFeasible D →
      R.moleculeLikelihood D ≤ R.moleculeLikelihood S) := by
  intro h
  apply DNARefutations.HistoricalMolecule.exact_conjecture_false
  intro S D L n R hv hb
  exact h S D L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb

/-- Historical bridging does not guarantee molecule ML with the original
per-vertex candidate restriction, even at the true length. -/
theorem molecule_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      D.len = S.len →
      R.MoleculeCircuitCandidate S → R.MoleculeCircuitCandidate D →
      R.moleculeLikelihood D ≤ R.moleculeLikelihood S) := by
  intro h
  apply molecule_per_occurrence_conjecture_false
  intro S D L R hL hLG hb hl hs hd _ _
  exact h S D L R hL hLG hb hl hs hd

/-- The strengthened same-length molecule guarantee also fails for the
fixed-reference binomial objective. -/
theorem molecule_per_occurrence_binomial_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      D.len = S.len →
      R.MoleculeCircuitCandidate S → R.MoleculeCircuitCandidate D →
      R.PerOccurrenceFeasible S → R.PerOccurrenceFeasible D →
      R.moleculeBinomialScore D ≤ R.moleculeBinomialScore S) := by
  intro h
  apply DNARefutations.HistoricalMolecule.binomial_conjecture_false
  intro S D L n R hv hb
  exact h S D L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb

/-- The original per-vertex molecule condition also fails for the
fixed-reference binomial objective. -/
theorem molecule_binomial_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      D.len = S.len →
      R.MoleculeCircuitCandidate S → R.MoleculeCircuitCandidate D →
      R.moleculeBinomialScore D ≤ R.moleculeBinomialScore S) := by
  intro h
  apply molecule_per_occurrence_binomial_conjecture_false
  intro S D L R hL hLG hb hl hs hd _ _
  exact h S D L R hL hLG hb hl hs hd

/-- Under actual-placement bridging, genuine molecule circuits of arbitrary
candidate length do not give an exact-ML guarantee either. -/
theorem variable_length_molecule_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.PlacementBridged →
      R.MoleculeCircuitCandidate S → R.MoleculeCircuitCandidate D →
      R.moleculeLikelihood D ≤ R.moleculeLikelihood S) := by
  intro h
  apply DNARefutations.VariableMolecule.exact_conjecture_false
  intro S D L n R hv hb
  exact h S D L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb

/-- The variable-length binomial guarantee fails even for competitors
whose class probabilities belong to its fixed-reference domain. -/
theorem variable_length_molecule_binomial_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.PlacementBridged →
      R.MoleculeCircuitCandidate S → R.MoleculeCircuitCandidate D →
      MoleculeBinomialDomain S D L →
      R.moleculeBinomialScore D ≤ R.moleculeBinomialScore S) := by
  intro h
  apply DNARefutations.VariableMolecule.binomial_conjecture_false
  intro S D L n R hv hb
  exact h S D L (ReadSample.ofIndexed R hv.2.2) hv.1 hv.2.1 hb

/-! ## Population likelihood and identifiability -/

/-- Population expected log likelihood is always maximized by the truth. -/
theorem population_truth_maximizes (S D : DNAGenome) (L : ℕ) (R : Population S L) :
    R.likelihood D ≤ R.likelihood S :=
  ResearchPopulation.truth_maximizes_population_likelihood S D L

/-- Stronger than the bridging implication: Gibbs' inequality gives
population maximality even without bridging and at unrestricted lengths.
This alone implies neither uniqueness nor finite-sample recovery. -/
theorem population_version_true_without_bridging :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len →
      ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood S := by
  intro S L R _ _ D
  exact population_truth_maximizes S D L R

/-- The population formulation of the 2016 bridging implication is
true: the truth maximizes expected log likelihood. This is maximality,
not uniqueness or a claim of finite-sample consistency. -/
theorem population_version_true :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len →
      R.HistoricallyBridged →
      ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood S := by
  intro S L R hL hLG _ D
  exact population_version_true_without_bridging S L R hL hLG D

/-- A population tie is exactly equality of the underlying read laws. -/
theorem population_tie_iff_same_read_law (S D : DNAGenome) (L : ℕ)
    (R : Population S L) :
    R.likelihood D = R.likelihood S ↔
      readLaw D L = readLaw S L :=
  ResearchPopulation.population_tie_iff_same_read_law S D L

/-- For a primitive truth at historical read lengths, complete-support
historical bridging is exactly the intrinsic P2 condition. -/
theorem historical_full_support_iff_p2 (S : DNAGenome) (L : ℕ)
    (R : Population S L) (hL : 2 ≤ L) (hLG : L ≤ S.len)
    (hprim : S.IsPrimitive) :
    R.HistoricallyBridged ↔
      PrimitiveP2 S L :=
  ⟨fun h => ⟨hprim, (HistoricalCompleteSupport.complete_support_iff_P2 S L hL hLG hprim).mp h⟩,
    fun h => (HistoricalCompleteSupport.complete_support_iff_P2 S L hL hLG hprim).mpr h.2⟩

/-- Primitive P2 genomes are uniquely optimal up to rotation. -/
theorem primitive_p2_population_theorem (S D : DNAGenome) (L : ℕ)
    (R : Population S L)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hD : PrimitiveP2 D L) :
    R.likelihood D ≤ R.likelihood S ∧
    (R.likelihood D = R.likelihood S → IsRotation D S) :=
  ResearchPopulation.primitive_p2_population_uniqueness DNA S L hL hS D hD

/-- With a primitive P2 truth, candidates shorter than twice its length are
identifiable without requiring them to be primitive or P2. -/
theorem one_sided_length_theorem (S D : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hlen : D.len < 2*S.len)
    (hsame : readLaw S L = readLaw D L) :
    IsRotation D S :=
  ResearchPopulation.one_sided_length_identifiability DNA S L hL hS D hlen hsame

/-- At the supplied correct length, historical bridging suffices for
population uniqueness up to rotation, even for periodic truths. -/
theorem population_version_unique :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len →
      R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D < R.likelihood S ∨ IsRotation D S := by
  intro S L R hL _ hbridge D hlen
  rcases lt_or_eq_of_le (population_truth_maximizes S D L R) with hlt | heq
  · exact Or.inl hlt
  · right
    have hlaw := (population_tie_iff_same_read_law S D L R).mp heq
    rcases S with ⟨G,hG,s⟩
    rcases D with ⟨K,hK,d⟩
    change K = G at hlen
    subst K
    have hspec : ∀ w : DNARead L, OrientedRigidity.specCount hG d w = OrientedRigidity.specCount hG s w := by
      intro w
      have hw := congrFun hlaw w
      unfold readLaw at hw
      rw [FiniteReadRecoveryGenome.circularReadPMF_eq_count,
        FiniteReadRecoveryGenome.circularReadPMF_eq_count] at hw
      have hn : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
      have hc := (div_left_inj' hn).mp hw
      exact_mod_cast hc
    exact ⟨rfl, HistoricalObservedOnlyUniqueness.historical_spectrum_rotation
      hG s d R.support hL hbridge hspec⟩

/-- At the known length, the truth is the unique population maximizer
modulo rotations exactly when the spectrum fibre has one rotation class. -/
theorem population_version_unique_iff_identifiable :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len →
      (spectrumFibreCard S L = 1 ↔
        ∀ D : DNAGenome, D.len = S.len →
          R.likelihood D < R.likelihood S ∨ IsRotation D S) := by
  intro S L R _ _
  exact KnownLengthIdentifiability.population_unique_iff S L R

/-- At known length, the chance of a strictly better likelihood than any
fixed nonrotation approaches one exponentially. The probability is over
actual nonempty iid read samples, not the deterministic population score.
Rotational competitors are counted as success. -/
theorem decay_rate :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len →
      R.HistoricallyBridged →
      ∀ D : DNAGenome,
        D.len = S.len →
        (ProbabilityOf r from R that
          r.likelihood D < r.likelihood S ∨ IsRotation D S).TendsToOneExponentially := by
  intro S L R hL hLG hb D hlen
  let E : ReadSample S L → Prop :=
    fun r => r.likelihood D < r.likelihood S ∨ IsRotation D S
  let F (m : ℕ) (t : DNAReadTuple L m) : Prop :=
    exactMultinomialLikelihood D L m t < exactMultinomialLikelihood S L m t ∨
      IsRotation D S
  have htransport (n : ℕ) :
      (R.sampleProbabilities E).probability n = R.probability (n+1) (F (n+1)) :=
    R.sampleProbabilities_eq_observed E n (F (n+1)) (fun _ => Iff.rfl)
  change (R.sampleProbabilities E).TendsToOneExponentially
  by_cases hrot : IsRotation D S
  · refine ⟨1,1,by norm_num,by norm_num,fun n => ?_⟩
    rw [htransport,show R.probability (n+1) (F (n+1)) = 1 by
      unfold Population.probability
      rw [ResearchStatistics.probability_congr S L (n+1) _ (fun _ => True)
        (fun _ => by simp [F,hrot])]
      rw [ResearchStatistics.probability_eq_eventProb]
      exact eventProb_univ (circularReadPMF S L) (n+1) (circularReadPMF_isPmf S L)]
    exact ⟨by nlinarith [Real.exp_pos (-(1:ℝ) * (n+1:ℝ))],le_rfl⟩
  · have hne : readLaw S L ≠ readLaw D L := by
      intro he
      have ht := (population_tie_iff_same_read_law S D L R).mpr he.symm
      rcases population_version_unique S L R hL hLG hb D hlen with hlt | hr
      · exact (ne_of_lt hlt) ht
      · exact hrot hr
    let ρ := hellinger (readLaw S L) (readLaw D L)
    have hρ : ρ < 1 := (hellinger_lt_one_iff_ne _ _
      (circularReadPMF_isPmf S L) (circularReadPMF_isPmf D L)).mpr hne
    have hρ0 : 0 ≤ ρ := hellinger_nonneg _ _
    refine ⟨1,1-ρ,by norm_num,sub_pos.mpr hρ,fun n => ?_⟩
    rw [htransport]
    refine ⟨?_,ResearchStatistics.probability_le_one S L (n+1) _⟩
    have herr : R.probability (n+1) (fun t => ¬ F (n+1) t) ≤ ρ^(n+1) := by
      unfold Population.probability
      rw [ResearchStatistics.probability_congr S L (n+1) _
        (fun t => tupleLikelihood (readLaw D L) (n+1) t ≥
          tupleLikelihood (readLaw S L) (n+1) t) (fun t => by
            simp only [F,hrot,or_false,not_lt]
            exact ResearchStatistics.exact_le_iff_tuple_le S D L (n+1) t)]
      exact circular_pairwise_bound S D L (n+1)
    have hpow : ρ^(n+1) ≤ Real.exp (-(1-ρ)*(n+1:ℝ)) := by
      have hbase : ρ ≤ Real.exp (-(1-ρ)) := by
        linarith [Real.one_sub_le_exp_neg (1-ρ)]
      have h := pow_le_pow_left₀ hρ0 hbase (n+1)
      rw [← Real.exp_nat_mul] at h
      convert h using 2; push_cast; ring
    have hsum := R.probability_add_complement (n+1) (F (n+1))
    linarith [herr.trans hpow]

/-- The exact criterion for exponentially reliable unique ML recovery
at known length, simultaneously over all nonrotational competitors. -/
theorem decay_rate_iff_identifiable :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len →
      (spectrumFibreCard S L = 1 ↔
        (ProbabilityOf r from R that
          ∀ D : DNAGenome, D.len = S.len →
            r.likelihood D < r.likelihood S ∨ IsRotation D S).TendsToOneExponentially) := by
  intro S L R _ _
  exact KnownLengthIdentifiability.decay_iff S L R

/-- If the known-length spectrum fibre is ambiguous, a single fixed
nonrotation ties the truth for every possible nonempty finite sample. -/
theorem same_length_nonidentifiability_persists :
    ∀ (S : DNAGenome) (L : ℕ),
      2 ≤ L → L ≤ S.len →
      spectrumFibreCard S L ≠ 1 →
      ∃ D : DNAGenome, D.len = S.len ∧ ¬ IsRotation D S ∧
        ∀ R : ReadSample S L, R.likelihood D = R.likelihood S := by
  intro S L _ _ h
  exact KnownLengthIdentifiability.persistent_tie S L h

/-- The least length compatible with the exact read law is the total
mass of the gcd-reduced spectrum, and every compatible length is a multiple. -/
theorem shortest_same_law_length (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L) :
    (∃ D : DNAGenome, D.len = S.len / spectrumGcd (readCount S L) ∧
      readLaw D L = readLaw S L) ∧
    ∀ D : DNAGenome, readLaw D L = readLaw S L →
      S.len / spectrumGcd (readCount S L) ∣ D.len :=
  StructuralLengthIdentifiability.shortest_same_law_length S L hL

/-- The exact structural test for identifiability under any length ceiling
containing the truth: singleton fibre, gcd one, and ceiling below double. -/
theorem bounded_length_structural_criterion (S : DNAGenome) (L B : ℕ)
    (hL : 2 ≤ L) (hG : S.len ≤ B) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      spectrumFibreCard S L = 1 ∧ spectrumGcd (readCount S L) = 1 ∧ B < 2*S.len :=
  StructuralLengthIdentifiability.bounded_identifiable_iff S L B hL hG

/-- In a singleton spectrum fibre, gcd-one is exactly primitivity. -/
theorem singleton_gcd_iff_primitive (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hf : spectrumFibreCard S L = 1) :
    spectrumGcd (readCount S L) = 1 ↔ S.IsPrimitive :=
  StructuralLengthIdentifiability.gcd_one_iff_primitive_of_singleton S L hL hf

/-- Bounded identification requires one spelling, a primitive truth,
and a ceiling strictly below twice the true length. -/
theorem bounded_length_primitive_criterion (S : DNAGenome) (L B : ℕ)
    (hL : 2 ≤ L) (hG : S.len ≤ B) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      spectrumFibreCard S L = 1 ∧ S.IsPrimitive ∧ B < 2*S.len :=
  StructuralLengthIdentifiability.bounded_identifiable_iff_primitive S L B hL hG

/-- Historical complete-support bridging of a primitive truth guarantees
strict population preference to every nonrotation below twice its length. -/
theorem population_version_unique_bounded_length :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len → S.IsPrimitive → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len < 2*S.len → ¬ IsRotation D S →
        R.likelihood D < R.likelihood S := by
  intro S L R hL hLG hprim hb D hlen hne
  have hp := (historical_full_support_iff_p2 S L R hL hLG hprim).mp hb
  apply lt_of_le_of_ne (population_truth_maximizes S D L R)
  intro heq
  exact hne (one_sided_length_theorem S D L hL hp hlen
    ((population_tie_iff_same_read_law S D L R).mp heq).symm)

/-- The factor-two boundary is exact: repeating any genome twice
produces a nonrotation with an identical read law and population score. -/
theorem doubled_length_nonidentifiability :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      ∃ D : DNAGenome, D.len = 2 * S.len ∧
        ¬ IsRotation D S ∧
        R.likelihood D = R.likelihood S := by
  intro S L R
  obtain ⟨D,hD,hlaw,hrot⟩ := ResearchPopulation.doubled_length_nonidentifiability S L
  exact ⟨D,hD,hrot,(population_tie_iff_same_read_law S D L R).mpr hlaw.symm⟩

/-- Known length and primitivity alone do not ensure population uniqueness.
The paper's AACAG/AAGAC example has an identical read law but fails
complete-support historical bridging. No number of reads distinguishes
these two genomes; this makes no assumption about ML tie-breaking. -/
theorem same_length_population_nonidentifiability :
    ∃ (S D : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L ∧ L ≤ S.len ∧ S.IsPrimitive ∧ D.IsPrimitive ∧
      D.len = S.len ∧ ¬ R.HistoricallyBridged ∧
      ¬ IsRotation D S ∧ R.likelihood D = R.likelihood S := by
  let S := SameLengthPopulationExample.truth
  let D := SameLengthPopulationExample.alternative
  let R : Population S 2 := Population.generated
  exact ⟨S,D,2,R,by decide,by decide,
    SameLengthPopulationExample.truth_primitive,
    SameLengthPopulationExample.alternative_primitive,rfl,
    SameLengthPopulationExample.not_bridged R,
    SameLengthPopulationExample.not_rotation,
    (population_tie_iff_same_read_law S D 2 R).mpr
      SameLengthPopulationExample.same_read_law.symm⟩

/-- At every read length at least two and genome length at least two greater,
a primitive genome can be identifiable without historical bridging, even at full support. -/
theorem same_length_population_identifiability_without_bridging :
    ∀ (G L : ℕ), 2 ≤ L → L+2 ≤ G →
      ∃ (S : DNAGenome) (R : Population S L),
        S.len = G ∧ S.IsPrimitive ∧ ¬ R.HistoricallyBridged ∧
          spectrumFibreCard S L = 1 := by
  intro G L hL hG
  let S := UnbridgeableIdentifiability.runGenome (G-1)
  let R : Population S L := .generated
  refine ⟨S,R,?_,UnbridgeableIdentifiability.run_primitive _,?_,
    UnbridgeableIdentifiability.fibre_one_positive _ L (by omega)⟩
  · change G-1+1 = G
    omega
  · exact UnbridgeableIdentifiability.not_bridged_length _ L hL (by omega) R

/-- Same-length complete spectra identify a primitive P2 truth. -/
theorem primitive_p2_complete_spectrum_uniqueness (S D : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hlen : D.len = S.len)
    (hspectrum : ∀ w, readCount S L w = readCount D L w) :
    IsRotation D S :=
  ResearchPopulation.primitive_p2_complete_spectrum_uniqueness S D L hL hS hlen hspectrum

/-- Normalized spectrum equality of primitive P2 genomes forces ordinary
spectrum equality and identical lengths. -/
theorem primitive_p2_equal_laws_equal_spectra (S D : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hD : PrimitiveP2 D L)
    (hsame : readLaw S L = readLaw D L) :
    S.len = D.len ∧ readCount S L = readCount D L :=
  ResearchPopulation.primitive_p2_equal_laws_equal_spectra S D L hL hS hD hsame

/-- Discarding the orientation of each read destroys primitive P2
identifiability at every read length, even allowing reverse-complement
rotations. Both genomes have length twice the read length. -/
theorem primitive_p2_strand_collapsed_nonidentifiability (L : ℕ)
    (hL : 2 ≤ L) :
    ∃ S D : DNAGenome, S.len = 2*L ∧ D.len = S.len ∧
      PrimitiveP2 S L ∧ PrimitiveP2 D L ∧
      ¬ IsRotation D S ∧ ¬ IsRotation D (reverseGenome S) ∧
      moleculeReadLaw S L = moleculeReadLaw D L := by
  obtain ⟨S,D,hs,hd,hS,hD,hne,hlaw⟩ := StrandCollapsedIdentifiability.ambiguity L hL
  exact ⟨S,D,hs,hd,hS,hD,fun h => hne (Or.inl h),
    fun h => hne (Or.inr h),hlaw⟩

/-! ## Finite-read probability and convergence -/

/-- Known-length joint probability of bridging and any incorrect ML tie or
defeat is bounded without enumerating candidate genomes. -/
theorem historical_fixed_length_error_bound (S : DNAGenome) (L n : ℕ)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hn : 0 < n) :
    let failure := fun r : DNAReadTuple L n => BridgingEvent S L n r ∧
      ∃ D : DNAGenome, D.len = S.len ∧ ¬ IsRotation D S ∧
        readLikelihood S r ≤ readLikelihood D r
    probability S L n failure ≤
      min 1 ((n+1:ℝ)^(readSupport S L).card * (1-1/(S.len:ℝ))^n) ∧
    probability S L n failure ≤
      (n+1:ℝ)^(readSupport S L).card * Real.exp (-(n:ℝ)/(S.len:ℝ)) :=
  ResearchStatistics.known_length_bridging_error_bound S L n hL hLG hn

/-- Conditional error at known length, when historical bridging has
positive probability. The probability is conditional, not a new objective. -/
theorem conditional_fixed_length_error_bound (S : DNAGenome) (L n : ℕ)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hn : 0 < n)
    (hb : 0 < probability S L n (BridgingEvent S L n)) :
    ConditionalBridgingError.conditionalEventProb (readLaw S L) n
      (fun r => ∃ D : DNAGenome, D.len = S.len ∧ ¬ IsRotation D S ∧
        readLikelihood S r ≤ readLikelihood D r) (BridgingEvent S L n) ≤
      min 1 ((n+1:ℝ)^(readSupport S L).card * (1-1/(S.len:ℝ))^n) /
      probability S L n (BridgingEvent S L n) :=
  ResearchStatistics.conditional_known_length_bridging_error_bound S L n hL hLG hn hb

/-- For a fixed branching truth with bridgeable full support, the probability
of bridging and strict unrestricted likelihood failure tends to one. -/
theorem joint_bridging_and_unrestricted_failure (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L)
    (hbridge : HistoricalSharedEndpoint.Feasible S L (readSupport S L))
    (hbranch : ¬ Nonbranching S L) :
    Tendsto (fun n => probability S L n (fun r => BridgingEvent S L n r ∧
      ¬ (∀ D : DNAGenome, readLikelihood D r ≤
        readLikelihood S r))) atTop (𝓝 1) :=
  ResearchStatistics.bridging_and_unrestricted_failure S L hL hbridge hbranch

/-- The probability that the truth is a maximizer over all lengths tends to
one for nonbranching support and zero for branching support. Ties count as
success here; this is not unique genome recovery. -/
theorem unrestricted_ml_dichotomy (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L) :
    Tendsto (fun n => probability S L n (fun r =>
      ∀ D : DNAGenome, readLikelihood D r ≤
        readLikelihood S r)) atTop
      (𝓝 (if Nonbranching S L then (1:ℝ) else 0)) :=
  ResearchStatistics.unrestricted_ml_dichotomy S L hL

/-- The probability of a wrong tie or defeat in a finite candidate family
has the explicit Hellinger-affinity bound. Distinct laws are counted once. -/
theorem finite_family_error_bound (S : DNAGenome) (alternatives : Finset DNAGenome)
    (L n : ℕ) :
    probability S L n (fun r =>
      ∃ D ∈ alternatives, readLikelihood S r ≤ readLikelihood D r) ≤
      ∑ q ∈ readLawFamily alternatives L, hellinger (readLaw S L) q ^ n :=
  ResearchRecovery.finite_family_error_bound S alternatives L n

/-- Exact probability of wrong ties or wins against all nonrotations at
the known length, when each true read type occurs at most once. -/
theorem clean_unit_spectrum_exact_error (S : DNAGenome) (L n : ℕ)
    (hunit : ∀ w : DNARead L, ExactReadLikelihood.readCount S L w ≤ 1) :
    probability S L n (fun r => ∃ D : DNAGenome, D.len = S.len ∧
      ¬ IsRotation D S ∧ readLikelihood S r ≤ readLikelihood D r) =
      ∑ J : (KnownLengthIdentifiability.alternatives S).powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (J.val.card + 1) •
          (∑ w : DNARead L, if ∀ D ∈ J.val, 0 < readLaw D L w then
              readLaw S L w else 0)^n :=
  ExactMLSupportUnion.clean_known_length_exact S L n hunit

/-- Conditional on an externally correct deterministic read-only decoder,
historical bridging certificates for the same observations identify one
rotation class. This does not assert that the decoder has been verified. -/
theorem historical_certificate_class_unique (L : ℕ)
    (decode : Finset (DNARead L) → GenomeClass)
    (hL : 2 ≤ L)
    (hdecode : ∀ (S : DNAGenome) (W : Finset (DNARead L)), 2 ≤ L → L ≤ S.len →
      HistoricalSharedEndpoint.Feasible S L W → decode W = rotationClass S)
    (S D : DNAGenome) (W : Finset (DNARead L))
    (hSlen : L ≤ S.len) (hDlen : L ≤ D.len)
    (hS : HistoricalSharedEndpoint.Feasible S L W)
    (hD : HistoricalSharedEndpoint.Feasible D L W) :
    rotationClass S = rotationClass D :=
  (hdecode S W hL hSlen hS).symm.trans (hdecode D W hL hDlen hD)

/-- A uniform bound on each candidate's affinity gives the finite-family
error estimate with its candidate count, without deduplication notation. -/
theorem finite_family_uniform_error_bound (S : DNAGenome)
    (alternatives : Finset DNAGenome) (L n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hbound : ∀ D ∈ alternatives, hellinger (readLaw S L) (readLaw D L) ≤ ρ) :
    probability S L n (fun r =>
      ∃ D ∈ alternatives, readLikelihood S r ≤ readLikelihood D r) ≤
      (alternatives.card : ℝ) * ρ ^ n := by
  classical
  have hsum : (∑ q ∈ readLawFamily alternatives L, hellinger (readLaw S L) q ^ n)
      ≤ (alternatives.card : ℝ) * ρ ^ n := by
    calc
      _ ≤ ∑ _q ∈ readLawFamily alternatives L, ρ ^ n := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hq
        exact pow_le_pow_left₀ (hellinger_nonneg _ _) (hbound D hD) n
      _ = ((readLawFamily alternatives L).card : ℝ) * ρ ^ n := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ n)
        exact_mod_cast (Finset.card_image_le (s := alternatives)
          (f := fun D => circularReadPMF D L))
  exact (finite_family_error_bound S alternatives L n).trans hsum

/-- A uniform Hellinger-affinity bound gives a sufficient read count.
The zero-affinity case needs only one read. -/
theorem finite_family_sample_size (S : DNAGenome) (alternatives : Finset DNAGenome)
    (L n : ℕ) (ρ δ : ℝ) (hne : alternatives.Nonempty)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (hbound : ∀ D ∈ alternatives, hellinger (readLaw S L) (readLaw D L) ≤ ρ)
    (hn : if ρ = 0 then 1 ≤ n else
      ⌈Real.log ((alternatives.card : ℝ) / δ) / Real.log (1 / ρ)⌉₊ ≤ n) :
    probability S L n (fun r =>
      ∃ D ∈ alternatives, readLikelihood S r ≤ readLikelihood D r) ≤ δ := by
  classical
  have hcard : 0 < (alternatives.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  apply (finite_family_uniform_error_bound S alternatives L n ρ hρ hbound).trans
  by_cases hz : ρ = 0
  · have hn' : 1 ≤ n := by simpa [hz] using hn
    rw [hz, zero_pow (by omega : n ≠ 0), mul_zero]
    exact hδ.le
  · have hp : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hz)
    have hlog : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hp).mpr hρ1)
    have hn' : ⌈Real.log ((alternatives.card : ℝ) / δ) / Real.log (1 / ρ)⌉₊ ≤ n := by
      simpa [hz] using hn
    have hceil := (Nat.le_ceil (Real.log ((alternatives.card : ℝ) / δ) /
      Real.log (1 / ρ))).trans (show (↑⌈Real.log ((alternatives.card : ℝ) / δ) /
        Real.log (1 / ρ)⌉₊ : ℝ) ≤ n by exact_mod_cast hn')
    have hmul := (div_le_iff₀ hlog).mp hceil
    rw [Real.log_div hcard.ne' hδ.ne', one_div, Real.log_inv] at hmul
    apply (Real.log_le_log_iff (mul_pos hcard (pow_pos hp n)) hδ).mp
    rw [Real.log_mul hcard.ne' (pow_pos hp n).ne', Real.log_pow]
    linarith

/-- Exact number of same-length rotation classes with a prescribed complete
spectrum, using normalized linear spelling counts at the divisor levels. -/
theorem spectrum_fibre_count (S : DNAGenome) (L : ℕ) :
    (spectrumFibreCard S L:ℚ) =
      ∑ k ∈ (spectrumGcd (readCount S L)).divisors,
        (Nat.totient (spectrumGcd (readCount S L)/k):ℚ)/
          ((spectrumGcd (readCount S L)/k:ℕ):ℚ) *
          levelWeight S.len L (readCount S L) k :=
  spectrumFibre_formula S L

/-- A gcd-one complete integer spectrum implies primitivity, without
any overlap or maximal-repeat hypotheses. -/
theorem spectrum_gcd_one_primitive (S : DNAGenome) (L : ℕ)
    (hg : spectrumGcd (readCount S L) = 1) :
    PopulationReduction.IsPrimitive S.sym :=
  primitive_of_spectrumGcd_one S.len_pos S.sym (L:=L) (by
    rw [← GenomeSpectrumFibre.readCount_eq_spec S L]
    exact hg)

/-- The exact spectrum fibre is a singleton if and only if the support
does not branch, or the spectrum is gcd-one with normalized count one. -/
theorem spectrum_fibre_singleton (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L) :
    spectrumFibreCard S L = 1 ↔
      Nonbranching S L ∨
        (spectrumGcd (readCount S L) = 1 ∧
          levelWeight S.len L (readCount S L) 1 = 1) :=
  spectrumFibre_singleton_iff S L hL

/-- Exact spectrum-fibre enumeration in terms of directed weighted
in-arborescences and degree factorials, for any positive-degree root. -/
theorem spectrum_fibre_graph_count (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (r : Fin (L-1) → DNA) (hr : 0 < SpectrumBEST.capacityDegree (readCount S L) r) :
    (spectrumFibreCard S L:ℚ) =
      ∑ k ∈ (spectrumGcd (readCount S L)).divisors,
        (Nat.totient (spectrumGcd (readCount S L)/k):ℚ)/
          ((spectrumGcd (readCount S L)/k:ℕ):ℚ) *
          SpectrumBEST.bestWeight (SpectrumBEST.rayCapacity (readCount S L) k) r :=
  SpectrumBEST.spectrumFibre_best S L (by omega) r hr

/-- Exact Möbius formula for primitive rotation classes at every
positive level of the complete spectrum's gcd-one ray. -/
theorem primitive_spectrum_orbit_count (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (r : Fin (L-1) → DNA) (hr : 0 < SpectrumBEST.capacityDegree (readCount S L) r)
    (h : ℕ) (hh : 0 < h) :
    (PrimitiveFibreCount.primitiveLevelCount S.len (readCount S L) h:ℚ) =
      ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d:ℚ)/d *
        SpectrumBEST.bestWeight (SpectrumBEST.rayCapacity (readCount S L) (h/d)) r :=
  PrimitiveFibreCount.genome_primitive_level_best S L (by omega) r hr h hh

/-- Summing the primitive-orbit counts over all compatible divisor
levels gives precisely the original same-length rotation-fibre size. -/
theorem spectrum_fibre_primitive_sum (S : DNAGenome) (L : ℕ) :
    (spectrumFibreCard S L:ℚ) =
      ∑ h ∈ (spectrumGcd (readCount S L)).divisors,
        (PrimitiveFibreCount.primitiveLevelCount S.len (readCount S L) h:ℚ) :=
  PrimitiveFibreCount.genome_fibre_primitive_sum S L

/-- The graph-factorial criterion for uniqueness at the truth's length. -/
theorem spectrum_fibre_graph_singleton (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (r : Fin (L-1) → DNA) (hr : 0 < SpectrumBEST.capacityDegree (readCount S L) r) :
    spectrumFibreCard S L = 1 ↔
      Nonbranching S L ∨
        (spectrumGcd (readCount S L) = 1 ∧
          SpectrumBEST.bestWeight (SpectrumBEST.rayCapacity (readCount S L) 1) r = 1) := by
  rw [spectrum_fibre_singleton S L hL,
    SpectrumBEST.levelWeight_best (readCount S L) S.len_pos (by omega) (by
      rw [GenomeSpectrumFibre.readCount_eq_spec]
      exact PopulationReduction.spec_sum_total S.len_pos S.sym)
      (SpectrumBEST.truth_capacity_balanced S L) r hr 1 (by decide)]

/-- The optimized positive likelihood-ratio moment gives a finite-read
error bound at least as sharp as the Hellinger bound. -/
theorem finite_family_one_sided_bound (S : DNAGenome)
    (alternatives : Finset DNAGenome) (L n : ℕ) (hn : 0 < n) :
    probability S L n (fun r =>
      ∃ D ∈ alternatives, readLikelihood S r ≤ readLikelihood D r) ≤
      ∑ q ∈ readLawFamily alternatives L, optimalMoment (readLaw S L) q ^ n :=
  genome_family_optimal_bound S alternatives L n hn

/-- The optimized exponential base is never larger than the Hellinger affinity. -/
theorem one_sided_base_le_hellinger (S D : DNAGenome) (L : ℕ) :
    optimalMoment (readLaw S L) (readLaw D L) ≤
      hellinger (readLaw S L) (readLaw D L) :=
  optimalMoment_le_hellinger _ _ (circularReadPMF_isPmf S L)
    (circularReadPMF_isPmf D L)

/-- When the alternative's read support is contained in the truth's,
moments beyond one cannot improve the optimized exponential base. -/
theorem one_sided_base_eq_restricted (S D : DNAGenome) (L : ℕ)
    (hs : ∀ w, readLaw S L w = 0 → readLaw D L w = 0) :
    optimalMoment (readLaw S L) (readLaw D L) =
      sInf (Set.range (fun t : {t : ℝ // 0<t ∧ t≤1} =>
        moment (readLaw S L) (readLaw D L) t)) :=
  optimalMoment_restricted _ _ (circularReadPMF_isPmf S L)
    (circularReadPMF_isPmf D L) hs

/-- Without support containment, restricting the moments to (0,1]
can give a strictly weaker exponent, even when the full base is zero. -/
theorem one_sided_base_can_strictly_improve :
    ∃ (S D : DNAGenome) (L : ℕ), 2 ≤ L ∧ L ≤ S.len ∧ L ≤ D.len ∧
      optimalMoment (readLaw S L) (readLaw D L) = 0 ∧
      0 < sInf (Set.range (fun t : {t : ℝ // 0<t ∧ t≤1} =>
        moment (readLaw S L) (readLaw D L) t)) := by
  obtain ⟨S,D,L,hL,hS,hD,hzero,hr⟩ :=
    OneSidedSupportMismatch.exists_strict_difference
  exact ⟨S,D,L,hL,hS,hD,hzero,by rw [hr]; norm_num⟩

/-- The exact pairwise error has the optimized one-sided exponential base,
including zero base (infinite exponent). Ties count as errors. -/
theorem pairwise_exact_error_rate (S D : DNAGenome) (L : ℕ) :
    Tendsto (fun n : ℕ => (probability S L n (fun r =>
      readLikelihood S r ≤ readLikelihood D r))^(1/(n:ℝ))) atTop
      (𝓝 (optimalMoment (readLaw S L) (readLaw D L))) := by
  have he (n : ℕ) : probability S L n (fun r =>
      readLikelihood S r ≤ readLikelihood D r) =
      OneSidedExactRate.pairError (readLaw S L) (readLaw D L) n := by
    change probability S L n (fun r => exactMultinomialLikelihood S L n r ≤ exactMultinomialLikelihood D L n r) = _
    rw [probability_congr S L n _ _ (fun r => exact_le_iff_tuple_le S D L n r)]
    exact probability_eq_eventProb S L n _
  simp_rw [he]
  exact OneSidedRateLimit.exact_base_limit _ _ (circularReadPMF_isPmf S L)
    (circularReadPMF_isPmf D L)

/-- A nonempty finite competitor family has the exponential base of its
worst competitor, even when read laws have different supports. -/
theorem finite_family_exact_error_rate (S : DNAGenome)
    (alternatives : Finset DNAGenome) (L : ℕ) (hne : alternatives.Nonempty) :
    Tendsto (fun n : ℕ => (probability S L n (fun r =>
      ∃ D ∈ alternatives, readLikelihood S r ≤ readLikelihood D r))^(1/(n:ℝ)))
      atTop (𝓝 (alternatives.sup' hne (fun D =>
        optimalMoment (readLaw S L) (readLaw D L)))) := by
  let f := fun D : DNAGenome => optimalMoment (readLaw S L) (readLaw D L)
  obtain ⟨D₀,hD₀,hEq⟩ := Finset.exists_mem_eq_sup' hne f
  have hmax : ∀ D ∈ alternatives, f D ≤ f D₀ := by
    intro D hD
    rw [← hEq]
    exact Finset.le_sup' f hD
  change Tendsto _ _ (𝓝 (alternatives.sup' hne f))
  rw [hEq]
  change Tendsto (fun n : ℕ => (probability S L n (CandidateError S alternatives L n))^(1/(n:ℝ))) _ _
  simp_rw [candidate_probability_eq]
  apply OneSidedRateLimit.family_base_limit _ (circularReadPMF_isPmf S L) _
    (readLawFamily_all_pmf alternatives L) (readLaw D₀ L)
  · exact Finset.mem_image.mpr ⟨D₀,hD₀,rfl⟩
  · intro q hq
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hq
    exact hmax D hD

/-- With a finite family of identifiable alternatives, the probability
that any competitor ties or beats the truth tends to zero. -/
theorem finite_family_consistency (S : DNAGenome) (alternatives : Finset DNAGenome)
    (L : ℕ) (hidentifiable : ∀ D ∈ alternatives, readLaw S L ≠ readLaw D L) :
    Tendsto (fun n => probability S L n (fun r =>
      ∃ D ∈ alternatives, readLikelihood S r ≤
        readLikelihood D r)) atTop (𝓝 0) :=
  ResearchRecovery.finite_family_error_tends_to_zero S alternatives L hidentifiable

/-- Almost surely every identifiable alternative eventually has strictly
smaller likelihood at all subsequent sample sizes. -/
theorem finite_family_strong_consistency (S : DNAGenome)
    (alternatives : Finset DNAGenome) (L : ℕ)
    (hidentifiable : ∀ D ∈ alternatives, readLaw S L ≠ readLaw D L) :
    ∀ᵐ x ∂readStream S L, ∃ N, ∀ n ≥ N, ∀ D ∈ alternatives,
      readLikelihood D (readPrefix n x) < readLikelihood S (readPrefix n x) :=
  ResearchRecovery.finite_family_strong_consistency S alternatives L hidentifiable

/-- The primitive P2 length bound is independent of the candidate genome. -/
theorem primitive_p2_length_bound (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) :
    S.len ≤ primitiveP2LengthBound L :=
  ResearchRecovery.primitive_p2_length_bound S L hL hS

/-- The uniform error bound uses the finite number of distinct competing
read laws and the linear-scale primitive P2 separation. -/
theorem primitive_p2_linear_error_bound (S : DNAGenome) (L n : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) :
    probability S L n (fun r =>
      ∃ D : DNAGenome, PrimitiveP2 D L ∧ ¬ IsRotation D S ∧
        readLikelihood S r ≤ readLikelihood D r) ≤
      ((primitiveP2CompetingLaws S L).card:ℝ) *
        Real.exp (-(n:ℝ)/(64*(primitiveP2LengthBound L:ℝ))) :=
  ResearchRecovery.primitive_p2_linear_error_bound S L n hL hS

/-- Every finite subfamily of nonrotational primitive P2 genomes admits
one uniform exponential error base strictly below one, for all read counts. -/
theorem primitive_p2_finite_family_recovery (S : DNAGenome)
    (alternatives : Finset DNAGenome) (L : ℕ) (hL : 2 ≤ L) (hS : PrimitiveP2 S L)
    (hD : ∀ D ∈ alternatives, PrimitiveP2 D L ∧ ¬ IsRotation D S) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n : ℕ,
      probability S L n (fun r =>
        ∃ D ∈ alternatives, readLikelihood S r ≤ readLikelihood D r) ≤
        (alternatives.card : ℝ) * ρ ^ n := by
  classical
  let B : ℝ := primitiveP2LengthBound L
  have hB : 1 ≤ B := by
    dsimp [B, primitiveP2LengthBound]
    unfold PrimitiveP2FiniteClass.maxLen
    have : 0 < Fintype.card DNA ^ (L - 1) := by positivity
    exact_mod_cast (show 1 ≤ 2 * Fintype.card DNA ^ (L - 1) by omega)
  let ρ : ℝ := 1 - 1 / (64 * B)
  have hρ : 0 ≤ ρ := by
    dsimp [ρ]
    have h : (1:ℝ) / (64 * B) ≤ 1 := (div_le_one (by positivity : 0 < 64 * B)).mpr (by linarith)
    linarith
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    have h : 0 < (1:ℝ) / (64 * B) := by positivity
    linarith
  refine ⟨ρ, hρ, hρ1, fun n => finite_family_uniform_error_bound S alternatives L n ρ hρ ?_⟩
  intro D hd
  have hgap := primitive_p2_linear_gap S D L hL hS (hD D hd).1 (hD D hd).2
  change 1 / (64 * B) ≤ 1 - hellinger (readLaw S L) (readLaw D L) at hgap
  dsimp [ρ]
  linarith

/-- Any prescribed error tolerance is eventually achieved against every
nonrotational primitive P2 candidate, without a supplied length bound. -/
theorem primitive_p2_ML_confidence (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, probability S L n (fun r =>
      ∃ D : DNAGenome, PrimitiveP2 D L ∧ ¬ IsRotation D S ∧
        readLikelihood S r ≤ readLikelihood D r) ≤ δ :=
  ResearchRecovery.primitive_p2_recovery S L hL hS δ hδ

/-- Almost-sure consistency of read laws for genomes with sublinear
log-likelihood regret. No length bound or unique-genome assumption. -/
theorem approximate_read_law_consistency (S : DNAGenome) (L : ℕ)
    (D : ℕ → DNAReadStream L → DNAGenome)
    (ε : ℕ → DNAReadStream L → ℝ)
    (h : ∀ᵐ x ∂readStream S L,
      (∀ n i, i < n+1 → 0 < readLaw (D n x) L (x i)) ∧
      Tendsto (fun n => ε n x / (n+1:ℝ)) atTop (𝓝 0) ∧
      ∀ n, orderedLogLikelihood S L (n+1) x -
        orderedLogLikelihood (D n x) L (n+1) x ≤ ε n x) :
    ∀ᵐ x ∂readStream S L,
      Tendsto (fun n => ∑ w, |readLaw (D n x) L w - readLaw S L w|) atTop (𝓝 0) :=
  ResearchRecovery.approximate_genome_read_law_consistency S L D ε h

/-- More reads need not improve the probability that the truth strictly
beats a single alternative in exact likelihood. -/
theorem finite_read_success_not_monotone :
    ¬ (∀ (S D : DNAGenome) (L : ℕ),
      2 ≤ L → L ≤ S.len → L ≤ D.len →
      Monotone (fun n => probability S L n
        (fun r => readLikelihood D r < readLikelihood S r))) :=
  DNAReadNonmonotonicity.not_monotone

/-- Branching support gives a polynomial decay rate for unrestricted
truth maximality. BranchingExcess counts independent flow directions. -/
theorem unrestricted_branching_ml_rate (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hbranch : ¬ Nonbranching S L) :
    (fun n : ℕ => probability S L n (fun r =>
      ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r)) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(-(BranchingExcess S L:ℝ)/2)) :=
  ResearchStatistics.unrestricted_branching_ml_rate S L hL hbranch

/-- Every fixed branching truth attains the branching-rate exponent along
multiples of its genome length, with ties counted as successes. -/
theorem unrestricted_branching_ml_sharp_multiples (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hbranch : ¬ Nonbranching S L) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℕ, 2 ≤ t →
      c * ((S.len*t:ℕ):ℝ)^(-(BranchingExcess S L:ℝ)/2) ≤
        probability S L (S.len*t) (fun r =>
          ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) ∧
      probability S L (S.len*t) (fun r =>
          ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) ≤
        C * ((S.len*t:ℕ):ℝ)^(-(BranchingExcess S L:ℝ)/2) := by
  have hc := UnrestrictedBranchingLimit.support_card_relation S L
  have hlt := lt_of_le_of_ne hc.1 (fun h => hbranch (hc.2.mpr h))
  have hex : 0 < UnrestrictedBranchingRate.excess S L := Nat.sub_pos_of_lt hlt
  obtain ⟨c,hc,hlo⟩ := BranchingPotentialBox.branching_lower_multiples S L hL hex
  obtain ⟨C,hC,hhi⟩ := UnrestrictedBranchingRate.unrestricted_branching_rate_bound S L hL hex
  refine ⟨c,C,hc,hC,fun t ht => ?_⟩
  have heq : probability S L (S.len*t) (fun r =>
      ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) =
      UnrestrictedBranchingRate.successProb S L (S.len*t) := by
    change probability S L (S.len*t) (ResearchStatistics.UnrestrictedML S L (S.len*t)) = _
    rw [ResearchStatistics.probability_congr S L (S.len*t) _ _
      (ResearchStatistics.unrestricted_ml_iff_iid S L (S.len*t))]
    exact ResearchStatistics.probability_eq_eventProb S L (S.len*t) _
  rw [heq]
  exact ⟨hlo t ht,hhi (S.len*t) (Nat.mul_pos S.len_pos (by omega))⟩

/-- For every fixed truth, a positive integer period dividing its length
characterizes sample sizes at which unrestricted maximality is possible:
off-period it is impossible, on-period it is eventually possible. -/
theorem unrestricted_ml_arithmetic_admissibility (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) :
    ∃ a N : ℕ, 0 < a ∧ a ∣ S.len ∧
      (∀ n : ℕ, ¬ a ∣ n →
        probability S L n (fun r =>
          ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) = 0) ∧
      (∀ n : ℕ, N ≤ n →
        (0 < probability S L n (fun r =>
          ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) ↔ a ∣ n)) := by
  obtain ⟨a,N,ha,hG,hzero,hpos⟩ :=
    BranchingArithmetic.eventual_arithmetic_admissibility S L hL
  have heq (n : ℕ) : probability S L n (fun r =>
      ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) =
      UnrestrictedBranchingRate.successProb S L n := by
    change probability S L n (ResearchStatistics.UnrestrictedML S L n) = _
    rw [ResearchStatistics.probability_congr S L n _ _
      (ResearchStatistics.unrestricted_ml_iff_iid S L n)]
    exact ResearchStatistics.probability_eq_eventProb S L n _
  refine ⟨a,N,ha,hG,fun n hn => ?_,fun n hn => ?_⟩
  · rw [heq]; exact hzero n hn
  · rw [heq]; exact hpos n hn

/-- Complete sharp branching rate with its eventual arithmetic period. -/
theorem unrestricted_branching_ml_sharp_admissible (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hbranch : ¬ Nonbranching S L) :
    ∃ a N : ℕ, ∃ c C : ℝ, 0 < a ∧ a ∣ S.len ∧ 0 < c ∧ 0 < C ∧
      (∀ n : ℕ, ¬ a ∣ n →
        probability S L n (fun r =>
          ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) = 0) ∧
      (∀ n : ℕ, N ≤ n → a ∣ n →
        c*(n:ℝ)^(-(BranchingExcess S L:ℝ)/2) ≤
          probability S L n (fun r =>
            ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) ∧
        probability S L n (fun r =>
            ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) ≤
          C*(n:ℝ)^(-(BranchingExcess S L:ℝ)/2)) := by
  have hc := UnrestrictedBranchingLimit.support_card_relation S L
  have hlt := lt_of_le_of_ne hc.1 (fun h => hbranch (hc.2.mpr h))
  have hex : 0 < UnrestrictedBranchingRate.excess S L := Nat.sub_pos_of_lt hlt
  obtain ⟨a,N,c,C,ha,hG,hc,hC,hzero,hsharp⟩ :=
    BranchingArithmetic.branching_sharp_admissible S L hL hex
  have heq (n : ℕ) : probability S L n (fun r =>
      ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) =
      UnrestrictedBranchingRate.successProb S L n := by
    change probability S L n (ResearchStatistics.UnrestrictedML S L n) = _
    rw [ResearchStatistics.probability_congr S L n _ _
      (ResearchStatistics.unrestricted_ml_iff_iid S L n)]
    exact ResearchStatistics.probability_eq_eventProb S L n _
  refine ⟨a,N,c,C,ha,hG,hc,hC,fun n hn => ?_,fun n hn hd => ?_⟩
  · rw [heq]; exact hzero n hn
  · rw [heq]; exact hsharp n hn hd

/-- Nonbranching support gives a finite-sample lower bound for unrestricted
truth maximality; m is the number of distinct true read words. -/
theorem unrestricted_nonbranching_ml_bound (S : DNAGenome) (L n : ℕ)
    (hL : 2 ≤ L) (hnb : Nonbranching S L) :
    let m := (readSupport S L).card
    1-(m:ℝ)*((m:ℝ)-1)*Real.exp (-2*(n:ℝ)/(m:ℝ)^2) ≤
      probability S L n (fun r =>
        ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r) :=
  ResearchStatistics.unrestricted_nonbranching_ml_bound S L n hL hnb

/-- Quantitative joint-event bound for bridging and unrestricted failure. -/
theorem joint_bridging_and_unrestricted_failure_rate (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L)
    (hbridge : HistoricalSharedEndpoint.Feasible S L (readSupport S L))
    (hbranch : ¬ Nonbranching S L) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      1-(S.len:ℝ)*(1-1/(S.len:ℝ))^n-C*(n:ℝ)^(-(BranchingExcess S L:ℝ)/2) ≤
        probability S L n (fun r => BridgingEvent S L n r ∧
          ¬ (∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood S r)) :=
  ResearchStatistics.bridging_and_unrestricted_failure_rate S L hL hbridge hbranch

/-- Distinct primitive P2 rotation classes have uniformly separated read laws. -/
theorem primitive_p2_linear_gap (S D : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hD : PrimitiveP2 D L)
    (hne : ¬ IsRotation D S) :
    1/(64*(primitiveP2LengthBound L:ℝ)) ≤
      1-hellinger (readLaw S L) (readLaw D L) :=
  ResearchRecovery.primitive_p2_linear_gap S D L hL hS hD hne

/-- Explicit sample threshold for any positive error tolerance. -/
theorem primitive_p2_linear_confidence (S : DNAGenome) (L n : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (δ : ℝ) (hδ : 0 < δ)
    (hn : 64*(primitiveP2LengthBound L:ℝ) *
      Real.log (((primitiveP2CompetingLaws S L).card:ℝ)/δ) ≤ n) :
    probability S L n (fun r =>
      ∃ D : DNAGenome, PrimitiveP2 D L ∧ ¬ IsRotation D S ∧
        readLikelihood S r ≤ readLikelihood D r) ≤ δ :=
  ResearchRecovery.primitive_p2_linear_confidence S L n hL hS δ hδ hn

/-- The earlier fourth-power exponential error bound for all primitive P2
alternatives. -/
theorem primitive_p2_uniform_error_bound (S : DNAGenome) (L n : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) :
    probability S L n (fun r =>
      ∃ D : DNAGenome, PrimitiveP2 D L ∧ ¬ IsRotation D S ∧
        readLikelihood S r ≤ readLikelihood D r) ≤
      ((primitiveP2CompetingLaws S L).card:ℝ) *
        Real.exp (-(n:ℝ)/(8*(primitiveP2LengthBound L:ℝ)^4)) :=
  ResearchRecovery.primitive_p2_uniform_error_bound S L n hL hS

/-- Every primitive P2 spectrum has greatest common divisor one. -/
theorem primitive_p2_spectrum_gcd_one (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) :
    ∀ d : ℕ, (∀ w, d ∣ readCount S L w) → d = 1 := by
  have h := ResearchPopulation.primitive_p2_spectrum_gcd_one S L hL hS
  exact h

/-! ## Length-regularized reconstruction -/

/-- A finite positive length ceiling guarantees attainment of exact ML. -/
theorem bounded_length_ml_exists (B L n : ℕ) (hB : 0 < B)
    (r : DNAReadTuple L n) :
    ∃ M : BoundedGenomeClass B, ∀ D : BoundedGenomeClass B,
      boundedClassLikelihood D r ≤ boundedClassLikelihood M r :=
  DNABoundedReadModel.bounded_ml_exists B L n hB r

/-- If the length ceiling is below twice the true length, the error
probability is exponentially small. No structural restriction on
competing rotation classes is needed. -/
theorem bounded_length_ml_error (S : DNAGenome) (B L n : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hG : S.len ≤ B)
    (hB : B < 2*S.len) :
    probability S L n (fun r => ∃ D : BoundedGenomeClass B,
      D ≠ boundedRotationClass S B hG ∧
      boundedClassLikelihood (boundedRotationClass S B hG) r ≤
        boundedClassLikelihood D r) ≤
      ((boundedClassCount B-1:ℕ):ℝ) *
        Real.exp (-(n:ℝ)/(8*(S.len:ℝ)^2*(B:ℝ)^2)) :=
  DNABoundedReadModel.bounded_ml_error S B L n hL hS hG hB

/-- Under the same length ceiling, almost surely the true rotation class
strictly beats every other candidate at all sufficiently large sample sizes. -/
theorem bounded_length_ml_consistency (S : DNAGenome) (B L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hG : S.len ≤ B)
    (hB : B < 2*S.len) :
    ∀ᵐ x ∂readStream S L, ∃ N, ∀ n ≥ N, ∀ D : BoundedGenomeClass B,
      D ≠ boundedRotationClass S B hG →
      boundedClassLikelihood D (readPrefix n x) <
        boundedClassLikelihood (boundedRotationClass S B hG) (readPrefix n x) :=
  DNABoundedReadModel.bounded_ml_consistency S B L hL hS hG hB

/-- A normalized geometric length prior on rotation classes restores
almost-sure unique MAP recovery of a primitive P2 truth. The posterior is
defined at every prefix, and the true class is strictly preferred eventually. -/
theorem geometric_map_consistency (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L)
    (β : ℝ) (hβ : 0 < β) (hβmax : β < geometricPriorLimit) :
    ∀ᵐ x ∂readStream S L,
      (∀ n, 0 < ∑' D : GenomeClass, geometricScore β (readPrefix n x) D) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ D : GenomeClass, D ≠ rotationClass S →
        geometricPosterior β (readPrefix n x) D <
          geometricPosterior β (readPrefix n x) (rotationClass S) :=
  genome_geometric_MAP S L hL hS β hβ hβmax

/-- A primitive truth has nonbranching support exactly when no two
starts spell the same overlap window. -/
theorem primitive_nonbranching_iff_no_repeated_overlap (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hprim : PopulationReduction.IsPrimitive S.sym) :
    Nonbranching S L ↔ ∀ a b : Fin S.len,
      S.window (L-1) a = S.window (L-1) b → a = b :=
  HistoricalCompleteSupport.primitive_nonbranching_iff_distinct_windows S L hL hprim

/-- A bridgeable complete support makes absence of bridging exponentially
unlikely for a fixed truth, even before conditioning on ML behavior. -/
theorem historical_bridging_failure_bound (S : DNAGenome) (L n : ℕ)
    (hbridge : HistoricalSharedEndpoint.Feasible S L (readSupport S L)) :
    probability S L n (fun r => ¬ BridgingEvent S L n r) ≤
      (S.len:ℝ)*(1-1/(S.len:ℝ))^n := by
  rw [ResearchStatistics.probability_eq_eventProb]
  exact ConceptualBranching.historical_failure_bound S L n hbridge

/-- At known length, bridging itself becomes likely and its joint event
with a wrong likelihood tie or win is exponentially small. -/
theorem known_length_recovery (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hbridge : R.HistoricallyBridged) :
    (∀ n, R.probability n (fun r => ¬ ObservedBridging S r) ≤
      (S.len:ℝ)*(1-1/(S.len:ℝ))^n) ∧
    (∀ n, 0 < n →
      R.probability n (fun r => ObservedBridging S r ∧ KnownLengthWrongML S r) ≤
        (n+1:ℝ)^R.support.card * Real.exp (-(n:ℝ)/(S.len:ℝ))) :=
  ⟨fun n => historical_bridging_failure_bound S L n hbridge,
    fun n hn => (historical_fixed_length_error_bound S L n hL hLG hn).2⟩

/-- The exact identifiability criterion for population uniqueness at any
finite length ceiling that includes the truth. -/
theorem bounded_length_population_unique_iff_identifiable
    (S : DNAGenome) (L B : ℕ) (R : Population S L) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      ∀ D : DNAGenome, D.len ≤ B →
        R.likelihood D < R.likelihood S ∨ IsRotation D S :=
  ExactLengthCriteria.bounded_population_iff S L B R

/-- At bounded length, the exact criterion for exponential simultaneous
strict recovery is absence of any nonrotational same-law candidate. -/
theorem bounded_length_decay_iff_identifiable
    (S : DNAGenome) (L B : ℕ) (R : Population S L) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      (ProbabilityOf r from R that
        ∀ D : DNAGenome, D.len ≤ B →
          r.likelihood D < r.likelihood S ∨ IsRotation D S).TendsToOneExponentially :=
  ExactLengthCriteria.decay_iff S L B R

/-- A ceiling that includes the truth gives almost-sure eventual
unique ML recovery iff no wrong candidate has the same read law. -/
theorem bounded_length_recovery_iff_identifiable
    (S : DNAGenome) (L B : ℕ) (R : Population S L) (hG : S.len ≤ B) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      R.AlmostSurelyEventually (fun _ r => IsUniqueMaximizer
        (boundedLikelihood B r) (boundedRotationClass S B hG)) :=
  ExactLengthCriteria.bounded_ae_iff S L B R hG

/-- With a length ceiling below twice the true length, ordinary ML is
attained and eventually uniquely correct. The finite error bound is
uniform over all rotation classes in that length universe. -/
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
      (boundedLikelihood B r) (boundedRotationClass S B hG)) := by
  have hp := (historical_full_support_iff_p2 S L R hL hLG hprim).mp hbridge
  exact ⟨fun n r => bounded_length_ml_exists B L n (by have := S.len_pos; omega) r,
    fun n => bounded_length_ml_error S B L n hL hp hG hB,
    bounded_length_ml_consistency S B L hL hp hG hB⟩

/-- With unrestricted lengths, truth maximality tends to one exactly in
the distinct-overlap case. Otherwise strict loss and bridging jointly
become typical. This concerns maximality, not unique selection. -/
theorem unrestricted_length_recovery (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (hprim : S.IsPrimitive) (hbridge : R.HistoricallyBridged) :
    R.ProbabilityTendsTo (fun _ r => IsMaximizer (likelihoodOf r) S)
      (if S.HasDistinctOverlapWindows L then 1 else 0) ∧
    (¬ S.HasDistinctOverlapWindows L →
      R.ProbabilityTendsTo (fun _ r => ObservedBridging S r ∧
        ¬ IsMaximizer (likelihoodOf r) S) 1) := by
  have hnb : Nonbranching S L ↔ Function.Injective (S.window (L-1)) :=
    HistoricalCompleteSupport.primitive_nonbranching_iff_distinct_windows S L hL hprim
  constructor
  · unfold Population.ProbabilityTendsTo Population.probability
      SourceFaithfulIs.Genome.HasDistinctOverlapWindows IsMaximizer likelihoodOf
    by_cases hi : Function.Injective (S.window (L-1))
    · have hn : Nonbranching S L := hnb.mpr hi
      simpa only [hi, hn, ite_true] using unrestricted_ml_dichotomy S L hL
    · have hn : ¬ Nonbranching S L := fun h => hi (hnb.mp h)
      simpa only [hi, hn, ite_false] using unrestricted_ml_dichotomy S L hL
  · intro hb
    exact joint_bridging_and_unrestricted_failure S L hL hbridge (fun hn => hb (hnb.mp hn))

/-- The exact criterion for geometric MAP is that the truth be the
unique shortest rotation class having its read law. -/
theorem geometric_prior_recovery_iff_identifiable
    (S : DNAGenome) (L : ℕ) (R : Population S L)
    (β : ℝ) (hβ : 0 < β) (hm : β < geometricPriorLimit) :
    (∀ D : DNAGenome, D.len ≤ S.len → readLaw D L = readLaw S L → IsRotation D S) ↔
      R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
        (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S)) :=
  ExactLengthCriteria.geometric_MAP_iff S L R β hβ hm

/-- A geometric length prior recovers exactly the genomes with a
singleton complete-spectrum fibre and gcd-one read counts. -/
theorem geometric_prior_structural_criterion (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (β : ℝ) (hβ : 0 < β) (hm : β < geometricPriorLimit) :
    (spectrumFibreCard S L = 1 ∧ spectrumGcd (readCount S L) = 1) ↔
      R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
        (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S)) :=
  (StructuralLengthIdentifiability.shortest_unique_iff S L hL).symm.trans
    (ExactLengthCriteria.geometric_MAP_iff S L R β hβ hm)

/-- Geometric MAP eventually uniquely recovers exactly the primitive
genomes with a singleton complete-spectrum fibre. -/
theorem geometric_prior_primitive_criterion (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (β : ℝ) (hβ : 0 < β) (hm : β < geometricPriorLimit) :
    (spectrumFibreCard S L = 1 ∧ S.IsPrimitive) ↔
      R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
        (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S)) :=
  (StructuralLengthIdentifiability.singleton_gcd_iff_primitive S L hL).symm.trans
    (geometric_prior_structural_criterion S L R hL β hβ hm)

/-- Exact asymptotic equivalence: no supplied ceiling is needed by MAP
to recover the same truths as ML with a ceiling equal to the true length. -/
theorem geometric_prior_iff_bounded_at_truth (S : DNAGenome) (L : ℕ) (R : Population S L)
    (β : ℝ) (hβ : 0 < β) (hm : β < geometricPriorLimit) :
    R.AlmostSurelyEventually (fun _ r => IsUniqueMaximizer
      (boundedLikelihood S.len r) (boundedRotationClass S S.len le_rfl)) ↔
    R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
      (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S)) :=
  ExactLengthCriteria.map_iff_bounded_at_truth S L R β hβ hm

/-- A geometric length prior restores attained MAP and almost-sure
eventual unique recovery, with positive predictive mass at every prefix. -/
theorem geometric_prior_recovery (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hprim : S.IsPrimitive)
    (hbridge : R.HistoricallyBridged)
    (β : ℝ) (hβ : 0 < β) (hm : β < geometricPriorLimit) :
    (∀ n (r : DNAReadTuple L n), PositiveMarginal β r → HasGeometricMAP β r) ∧
    R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
      (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S)) := by
  have hp := (historical_full_support_iff_p2 S L R hL hLG hprim).mp hbridge
  refine ⟨?_, geometric_map_consistency S L hL hp β hβ hm⟩
  intro n r hmarg
  have hgeom : (Fintype.card DNA:ℝ)*β < 1 := by
    rw [geometricPriorLimit_value] at hm
    norm_num [DNA]
    linarith
  exact LengthPriorMAP.exists_orbit_MAP_of_positive_marginal β hβ hgeom L n r hmarg

/-- Theorem 3.1: the same primitive bridgeable truth in four candidate
universes. All probability bounds and optimization domains are explicit;
the vocabulary of maximizers and almost-sure events is reusable. -/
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
        (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S))) := by
  obtain ⟨hb,he⟩ := known_length_recovery S L R hL hLG hbridge
  obtain ⟨hu,hf⟩ := unrestricted_length_recovery S L R hL hprim hbridge
  exact ⟨hb,he,fun B hG hB => bounded_length_recovery S L R hL hLG hprim hbridge B hG hB,
    hu,hf,fun β hβ hm => geometric_prior_recovery S L R hL hLG hprim hbridge β hβ hm⟩

/-- Among primitive competitors of arbitrary positive length, a primitive
truth is determined by its oriented read law exactly when its read support
is nonbranching. No P2 assumption is required. -/
theorem primitive_population_identifiable_iff_nonbranching
    (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hS : PopulationReduction.IsPrimitive S.sym) :
    (∀ D : DNAGenome, PopulationReduction.IsPrimitive D.sym →
      readLaw D L = readLaw S L → IsRotation D S) ↔ Nonbranching S L := by
  have hnorm (D : DNAGenome) :
      readLaw D L = readLaw S L ↔ ∀ w : DNARead L,
        OrientedRigidity.specCount (L:=L) S.len_pos S.sym w * D.len =
        OrientedRigidity.specCount (L:=L) D.len_pos D.sym w * S.len := by
    have hm (A : DNAGenome) (w : DNARead L) :
        readLaw A L w = (OrientedRigidity.specCount (L:=L) A.len_pos A.sym w:ℝ)/A.len := by
      unfold readLaw
      rw [← readMass_eq_circularReadPMF]
      unfold readMass
      push_cast
      rw [readCount_eq_spec]
    have hd : (D.len:ℝ) ≠ 0 := by exact_mod_cast D.len_pos.ne'
    have hs : (S.len:ℝ) ≠ 0 := by exact_mod_cast S.len_pos.ne'
    constructor
    · intro h w
      have he := congrFun h w
      rw [hm,hm] at he
      have hc := (div_eq_div_iff hd hs).mp he
      exact_mod_cast hc.symm
    · intro h
      funext w
      rw [hm,hm]
      apply (div_eq_div_iff hd hs).mpr
      exact_mod_cast (h w).symm
  have heq : ScalarPrimitive.Identifiable S.len_pos (show 1<L by omega) S.sym ↔
      (∀ D : DNAGenome, PopulationReduction.IsPrimitive D.sym →
        readLaw D L = readLaw S L → IsRotation D S) := by
    constructor
    · intro h D hp he
      exact h D.len D.sym D.len_pos hp ((hnorm D).mp he)
    · intro h m d hm hp he
      let D : DNAGenome := ⟨m,hm,d⟩
      exact h D hp ((hnorm D).mpr he)
  rw [← heq]
  exact ScalarPrimitive.identifiable_iff_nonbranching (hG:=S.len_pos)
    (hL:=show 1<L by omega) hS

/-! ## Unrestricted length and flow certificates -/

open OrientedRigidity

/-- Positive integer circulations on the complete truth support of total
genome length are exactly the spectra of same-length circular genomes. -/
theorem same_length_spectrum_realization (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (c : DNARead L → ℕ) :
    ((∀ w, 0 < c w ↔ 0 < readCount S L w) ∧
      PopulationReduction.CircBalanced winPrefix winSuffix c ∧
      (∑ w, c w) = S.len) ↔
      ∃ D : DNAGenome, D.len = S.len ∧
        readCount D L = c ∧ (∀ w, 0 < readCount D L w ↔ 0 < readCount S L w) := by
  classical
  constructor
  · rintro ⟨hs, hb, ht⟩
    obtain ⟨_, hne, hc⟩ := UnrestrictedRationalRealization.readMass_support S L
    have hsup : ∀ w : DNARead L,
        w ∈ OrientedRigidity.support S.len_pos S.sym ↔ 0 < c w := by
      intro w
      exact (PopulationReduction.mem_support_iff S.len_pos S.sym w).trans (hs w).symm
    obtain ⟨m, hm, W, hW, hlen⟩ := ScalarPrimitive.spell_exists_circulation
      S.len_pos S.sym (by omega : 1 < L) c hb _ hsup hne hc ht
    let D : DNAGenome := ⟨m, hm, W⟩
    have heq : readCount D L = c := hW
    exact ⟨D, hlen, heq, fun w => by rw [heq]; exact hs w⟩
  · rintro ⟨D, hl, hc, hs⟩
    rw [← hc]
    exact ⟨hs, UnrestrictedRationalRealization.readCount_balanced D L,
      (PopulationReduction.spec_sum_total (L := L) D.len_pos D.sym).trans hl⟩

/-- If no length-(L-1) word occurs more than twice in the truth, all
same-length candidates with the same complete support have its spectrum. -/
theorem same_length_short_repeat_rigidity (S D : DNAGenome) (L : ℕ)
    (hlen : D.len = S.len)
    (hsupp : ∀ w, 0 < readCount D L w ↔ 0 < readCount S L w)
    (hcap : ∀ w : DNARead (L-1), readCount S (L-1) w ≤ 2) :
    readCount D L = readCount S L := by
  classical
  have hs : ∀ w : DNARead L,
      w ∈ OrientedRigidity.support S.len_pos S.sym ↔ 0 < readCount D L w :=
    fun w => (PopulationReduction.mem_support_iff S.len_pos S.sym w).trans (hsupp w).symm
  have hb := UnrestrictedRationalRealization.readCount_balanced D L
  have hzero : ∀ w : DNARead L, w ∉ OrientedRigidity.support S.len_pos S.sym →
      readCount D L w = 0 :=
    fun w hw => Nat.eq_zero_of_not_pos (fun h => hw ((hs w).mpr h))
  have hreduce (f : DNARead L → DNARead (L-1)) (v : DNARead (L-1)) :
      (∑ e ∈ (Finset.univ.filter (fun e => f e = v)), readCount D L e) =
      ∑ e ∈ ((OrientedRigidity.support S.len_pos S.sym).filter (fun e => f e = v)),
        readCount D L e := by
    symm
    apply Finset.sum_subset
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
    · intro e he hn
      exact hzero e (fun h => hn (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp he).2⟩))
  have hbal : Balanced winPrefix winSuffix
      (genomeNodes (L := L) S.len_pos S.sym) (support S.len_pos S.sym) (readCount D L) := by
    intro v _
    have hv := hb v
    unfold PopulationReduction.eOut PopulationReduction.eIn at hv
    rw [hreduce winPrefix, hreduce winSuffix] at hv
    exact hv
  have ht : (∑ e ∈ OrientedRigidity.support S.len_pos S.sym, readCount D L e) = S.len := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun e _ he => hzero e he)]
    exact (PopulationReduction.spec_sum_total (L := L) D.len_pos D.sym).trans hlen
  exact funext (OrientedRigidity.rigidity_same_spectrum S.len_pos S.sym
    (readCount D L) hs hbal ht (fun k _ => hcap k))

open RationalBalancedDensity UnrestrictedRationalFlowMax UnrestrictedFlowSupremum

/-- Maximizing over all finite genomes has the same supremum as maximizing
over normalized real balanced read laws; the latter maximum is attained. -/
theorem unrestricted_likelihood_supremum (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (R : PossiblyEmptyReadSample S L) :
    ∃ p : DNARead L → ℝ, RealBalancedLaw L p ∧
      (∀ q : DNARead L → ℝ, RealBalancedLaw L q →
        R.orderedLikelihood q ≤ R.orderedLikelihood p) ∧
      0 < R.orderedLikelihood p ∧
      IsLUB (Set.range fun D : DNAGenome => (R.likelihood D : ℝ))
        (R.lawLikelihood p) :=
  unrestricted_multinomial_supremum S L R.size (by omega) R.reads

/-- A finite-genome ML maximizer exists exactly when a real-flow optimum
can be chosen rational with connected positive support. -/
theorem unrestricted_ml_attainment_iff (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (R : PossiblyEmptyReadSample S L) :
    HasMaximizer R.likelihood ↔
    (∃ q : DNARead L → ℚ, BalancedLaw L q ∧
      (∀ p : DNARead L → ℝ, RealBalancedLaw L p →
        R.orderedLikelihood p ≤ R.orderedLikelihood (fun w => (q w:ℝ))) ∧
      PopulationReduction.WeakConn winPrefix winSuffix
        (Finset.univ.filter fun w => 0 < q w)) :=
  multinomial_max_exists_iff_rational_connected S L R.size (by omega) R.reads

/-- A specified circular genome is a global exact-ML maximizer precisely
when its observed reads have positive mass and a rational vertex potential
satisfies the support equalities and the absent-edge inequalities. -/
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
  UnrestrictedPotentialCertificate.exact_multinomial_max_iff_potential S L n (by omega) r

/-- For a positive sample with balanced empirical counts, unrestricted
exact maximum likelihood is attained if and only if its observed read
support is connected. -/
theorem balanced_sample_ml_attainment_iff (L n : ℕ) (hL : 2 ≤ L)
    (hn : 0 < n) (r : DNAReadTuple L n)
    (hb : PopulationReduction.CircBalanced winPrefix winSuffix (observedCount r)) :
    (∃ M : DNAGenome, ∀ D : DNAGenome, readLikelihood D r ≤ readLikelihood M r) ↔
      PopulationReduction.WeakConn winPrefix winSuffix
        (Finset.univ.filter fun w => 0 < observedCount r w) :=
  BalancedSampleAttainment.balanced_multinomial_attainment_iff_connected L n (by omega) hn r hb

/-- Even valid finite samples from primitive truths need not have a
maximizing finite circular genome of unrestricted length. -/
theorem unrestricted_ml_not_always_attained :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → S.IsPrimitive →
      ∃ M : DNAGenome, ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood M) := by
  intro h
  let S : DNAGenome := IrrationalOptimizerWitness.truth
  let R : ReadSample S 3 := ⟨7,IrrationalOptimizerWitness.starts,by decide⟩
  obtain ⟨M,hM⟩ := h S 3 R (by decide) (by decide)
    IrrationalOptimizerWitness.truth_primitive
  have he : R.reads = IrrationalOptimizerWitness.reads :=
    funext fun i => (IrrationalOptimizerWitness.reads_realized i).symm
  apply IrrationalOptimizerWitness.no_multinomial_max
  refine ⟨M,fun D => ?_⟩
  have hh := hM D
  unfold PublicReadModel.ReadSample.likelihood ResearchQuestions.IndexedReadSample.likelihood at hh
  change exactMultinomialLikelihood D 3 7 R.reads ≤ exactMultinomialLikelihood M 3 7 R.reads at hh
  rwa [he] at hh

/-- The primitive-P2 separation order is sharp for every read length:
there exist nonidentical laws attaining Hellinger gap at most 1/B. -/
theorem primitive_p2_linear_gap_sharpness (L : ℕ) (hL : 2 ≤ L) :
    ∃ S D : DNAGenome, PrimitiveP2 S L ∧ PrimitiveP2 D L ∧
      D.len = S.len+1 ∧ readLaw S L ≠ readLaw D L ∧
      1 - hellinger (readLaw S L) (readLaw D L) ≤
        1 / (primitiveP2LengthBound L : ℝ) := by
  obtain ⟨S,D,hSlen,hDlen,hSp,hDp,hSP,hDP,hneq,_,hgap⟩ :=
    DeBruijnSharpness.exists_sharp_family (α:=DNA) (L-1) (by omega) (by decide)
  rw [show L-1+1=L by omega] at hSP hDP hneq hgap
  refine ⟨S,D,⟨hSp,hSP⟩,⟨hDp,hDP⟩,hDlen,hneq,?_⟩
  have hB : primitiveP2LengthBound L = 2*S.len := by
    rw [primitiveP2LengthBound_formula,hSlen]
    norm_num [DNA]
  rw [hB,Nat.cast_mul,Nat.cast_ofNat]
  exact hgap

/-! ## Physical molecule flows (unit-advance overlaps) -/

open PhysicalOrbitGraph PhysicalFlowML Section62PhysicalEdgeOrbit
open BidirectedEulerian.SignedBiGraph BidirectedWeightedEuler

/-- Connected balanced nonempty integral physical flows have exactly the
same length-spectrum image as circular genomes supported on the graph.
The graph retains both strand tags, even at palindromes. -/
theorem physical_full_overlap_image_iff (L G : ℕ) (hL : 0<L)
    (verts : List (DNARead L)) (hv : ∀ w ∈ verts, representative w=w)
    (c : DNARead L → ℕ) :
    (∃ D : DNAGenome, (∀ i : Fin D.len, representative (D.window L i) ∈ verts) ∧
      D.len=G ∧ (encoding L).spectrum D=c) ↔
    (∃ f : OrbitID L verts → ℕ, 0 < ∑ e,f e ∧
      (∀ v : DNARead L, (∑ e,f e*physPos (v,false) e.val) =
        ∑ e,f e*physNeg (v,false) e.val) ∧
      (physicalGraph L verts).SupportConnected (positiveEdges f) ∧
      (∑ e,f e)=G ∧ flowSpectrum f=c) := by
  simpa only [GenomeCandidate,FlowCandidate,flowLength,flowSpectrum,and_assoc] using PhysicalFlowML.image_iff hL verts hv G c

/-- Matched length-spectrum pairs have identical optimality for any
score and admissibility predicate on that pair, including the exact
multinomial or the fixed-reference-length binomial score. -/
theorem physical_full_overlap_optimality (L G : ℕ) (hL : 0<L)
    (verts : List (DNARead L)) (hv : ∀ w ∈ verts, representative w=w)
    (allowed : ℕ → (DNARead L → ℕ) → Prop)
    (score : ℕ → (DNARead L → ℕ) → ℚ) (c : DNARead L → ℕ) :
    (∀ D : DNAGenome, GenomeCandidate verts D →
      allowed D.len ((encoding L).spectrum D) →
      score D.len ((encoding L).spectrum D) ≤ score G c) ↔
    (∀ f : OrbitID L verts → ℕ, FlowCandidate verts f →
      allowed (flowLength f) (flowSpectrum f) →
      score (flowLength f) (flowSpectrum f) ≤ score G c) :=
  constrained_maximizer_iff hL verts hv allowed score G c

/-- The finite molecule likelihood is the actual iid class-count
probability, including its multinomial coefficient. -/
theorem molecule_likelihood_is_count_probability {S : DNAGenome} {L : ℕ}
    (R : PossiblyEmptyReadSample S L) (D : DNAGenome) :
    (R.moleculeLikelihood D:ℝ) =
      eventProb (moleculeReadLaw D L) R.size
        (fun t => ∀ v, CountTupleFibre.count t v=R.moleculeCounts v) :=
  MoleculeLawTransport.likelihood_eq_count_event R.indexed D

/-- The population molecule objective is maximal at truth, with equality
precisely when the normalized molecule laws coincide. -/
theorem molecule_population_maximality (S D : DNAGenome) (L : ℕ) :
    PopulationGibbs.PopLogLik (moleculeReadLaw S L) (moleculeReadLaw D L) ≤
      PopulationGibbs.PopLogLik (moleculeReadLaw S L) (moleculeReadLaw S L) ∧
    (PopulationGibbs.PopLogLik (moleculeReadLaw S L) (moleculeReadLaw D L) =
      PopulationGibbs.PopLogLik (moleculeReadLaw S L) (moleculeReadLaw S L) ↔
        moleculeReadLaw D L=moleculeReadLaw S L) :=
  ⟨MoleculeLawTransport.population_maximal S D L,MoleculeLawTransport.population_tie_iff S D L⟩

/-! ## Spelling-reduced variable-overlap physical flows -/

/-- A connected balanced integral flow on the spelling-reduced physical
graph has a single circular genome with the exact extension length and
the exact counts of all observed molecule classes. -/
theorem physical_reduced_flow_realization (L minimumOverlap : ℕ)
    (verts : List (DNARead L)) (hv : ∀ v ∈ verts, representative v=v)
    (f : PhysicalReducedGraph.OrbitID L minimumOverlap verts → ℕ)
    (hn : 0 < ∑ e,f e)
    (hb : ∀ v : DNARead L, (∑ e,f e*physPos (v,false) e.val) =
      ∑ e,f e*physNeg (v,false) e.val)
    (hc : (PhysicalReducedGraph.physicalGraph L minimumOverlap verts).SupportConnected
      (positiveEdges f)) :
    ∃ D : DNAGenome, D.len=PhysicalReducedRealization.flowLength f ∧
      ∀ v ∈ verts, (encoding L).spectrum D v=∑ e,f e*physPos (v,false) e.val :=
  PhysicalReducedRealization.reduced_flow_realization verts hv f hn hb hc

/-- With every observed class represented in the graph, this realization
preserves the actual exact multinomial likelihood. Unobserved windows
are allowed, and the denominator uses the full spelled length. -/
theorem physical_reduced_flow_exact_likelihood {S : DNAGenome} (L minimumOverlap : ℕ)
    (R : PossiblyEmptyReadSample S L) (verts : List (DNARead L))
    (hv : ∀ v ∈ verts, representative v=v)
    (hR : ∀ v : DNARead L, 0 < R.moleculeCounts v → v ∈ verts)
    (f : PhysicalReducedGraph.OrbitID L minimumOverlap verts → ℕ)
    (hn : 0 < ∑ e,f e)
    (hb : ∀ v : DNARead L, (∑ e,f e*physPos (v,false) e.val) =
      ∑ e,f e*physNeg (v,false) e.val)
    (hc : (PhysicalReducedGraph.physicalGraph L minimumOverlap verts).SupportConnected
      (positiveEdges f)) :
    ∃ D : DNAGenome, D.len=PhysicalReducedRealization.flowLength f ∧
      (∀ v ∈ verts, (encoding L).spectrum D v=∑ e,f e*physPos (v,false) e.val) ∧
      R.moleculeLikelihood D=PhysicalReducedRealization.reducedFlowLikelihood R.indexed f :=
  PhysicalReducedRealization.reduced_flow_likelihood R.indexed verts hv hR f hn hb hc


/-! ## Noisy reads: the exact structural criterion and quantitative recovery -/

/-- The truth maximizes population likelihood under every valid known
symmetric substitution rate. No bridging assumption is needed. -/
theorem noisy_population_version :
    ∀ (ε : ℝ) (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L),
      0 ≤ ε → ε ≤ 1 → 2 ≤ L → L ≤ S.len →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S :=
  fun ε S L R h0 h1 _ _ D _ => NoisyReadModel.population_maximal ε h0 h1 S L R D

/-- At known length, independent symmetric substitution noise preserves
population identifiability except at the completely randomizing rate 3/4. -/
theorem noisy_population_unique_iff :
    ∀ (ε : ℝ) (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L),
      0 ≤ ε → ε ≤ 1 → 2 ≤ L → L ≤ S.len →
      ((ε ≠ 3/4 ∧ spectrumFibreCard S L = 1) ↔
        ∀ D : DNAGenome, D.len = S.len →
          R.likelihood D < R.likelihood S ∨ IsRotation D S) :=
  fun ε S L R h0 h1 _ _ => NoisyReadModel.population_unique_all_iff ε h0 h1 S L R

/-- Exact finite-sample dichotomy at known length. Failure means that
at least one nonrotation ties or beats the truth in exact ML.
At every fixed nonsingular rate with a singleton spectrum fibre the
explicit exponent is positive; otherwise failure is certain. -/
theorem noisy_explicit_failure_bound :
    ∀ (ε : ℝ) (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L),
      0 ≤ ε → ε ≤ 1 → 2 ≤ L → L ≤ S.len →
      ((ε ≠ 3/4 ∧ spectrumFibreCard S L = 1) →
        ∀ n : ℕ, R.failureProbability n ≤
          min 1 ((4:ℝ)^S.len * Real.exp (-(n:ℝ) *
            ((1-4*ε/3)^(2*L)/(2*(S.len:ℝ)^2))))) ∧
      (¬ (ε ≠ 3/4 ∧ spectrumFibreCard S L = 1) →
        ∀ n : ℕ, R.failureProbability n = 1) :=
  by
    intro ε S L R h0 h1 hL _
    constructor
    · rintro ⟨he,hi⟩ n
      exact le_min (NoisyReadModel.failureProbability_le_one ε h0 h1 S L R n)
        (NoisyRecovery.failure_le ε h0 h1 he S L (by omega) R hi n)
    · exact NoisyRecovery.failure_eq_one ε h0 h1 S L R

/-- The sharp known-length strict-ML error at informative interior noise. -/
theorem noisy_decay_rate (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (h0 : 0 < ε) (h1 : ε < 1)
    (hne : ε ≠ 3/4) (hf : spectrumFibreCard S L = 1) :
    asymptotically of n function R.failureProbability n
      in Θ (R.failureBase^n / Real.sqrt n) :=
  AsymptoticReadModel.noisy_theta ε S L R h0 h1 hne hf

/-- The exact exponential base at every valid substitution rate. -/
theorem noisy_failure_root (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Filter.Tendsto (fun n : ℕ => (R.failureProbability n)^(1/(n:ℝ)))
      Filter.atTop (nhds R.failureBase) :=
  AsymptoticReadModel.noisy_root ε S L R h0 h1

/-- The exact base is strictly below one under identifiability. -/
theorem noisy_failure_base_lt_one (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hne : ε ≠ 3/4) (hf : spectrumFibreCard S L = 1) :
    R.failureBase < 1 :=
  R.failureBase_lt_one h0 h1 hne hf

/-- The complete support-sensitive classification of the clean error. -/
theorem clean_decay_rate (S : DNAGenome) (L : ℕ) (R : Population S L) :
    (R.failureBase = 0 → ∀ n : ℕ, 0 < n → R.failureProbability n = 0) ∧
    (R.HasDominantBoundary →
      asymptotically of n function R.failureProbability n in Θ (R.failureBase^n)) ∧
    (0 < R.failureBase → ¬ R.HasDominantBoundary →
      asymptotically of n function R.failureProbability n in Θ (R.failureBase^n / Real.sqrt n)) :=
  AsymptoticReadModel.clean_classification S L R

/-- The clean strict error has this exact exponential base. -/
theorem clean_failure_root (S : DNAGenome) (L : ℕ) (R : Population S L) :
    Filter.Tendsto (fun n : ℕ => (R.failureProbability n)^(1/(n:ℝ)))
      Filter.atTop (nhds R.failureBase) :=
  AsymptoticReadModel.clean_root S L R

/-- An identifiable clean truth has a strictly subunit failure base. -/
theorem clean_failure_base_lt_one (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hf : spectrumFibreCard S L = 1) :
    R.failureBase < 1 :=
  AsymptoticReadModel.clean_base_lt_one S L R hf

/-- The classification also covers the endpoints of the substitution model. -/
theorem noisy_error_classification (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (R.failureBase = 0 → ∀ n : ℕ, 0 < n → R.failureProbability n = 0) ∧
    (R.HasDominantBoundary →
      asymptotically of n function R.failureProbability n in Θ (R.failureBase^n)) ∧
    (0 < R.failureBase → ¬ R.HasDominantBoundary →
      asymptotically of n function R.failureProbability n in Θ (R.failureBase^n / Real.sqrt n)) :=
  AsymptoticReadModel.noisy_classification ε S L R h0 h1

/-- Uninformative noise or an ambiguous clean spectrum forces a wrong tie. -/
theorem noisy_nonidentifiability (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (h : ¬ (ε ≠ 3/4 ∧ spectrumFibreCard S L = 1)) :
    ∀ n : ℕ, R.failureProbability n = 1 :=
  NoisyRecovery.failure_eq_one ε h0 h1 S L R h

end AssemblyP1.Headlines
