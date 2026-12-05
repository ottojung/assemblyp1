import AssemblyP1.ResearchAnswers
import AssemblyP1.ResearchPopulation
import AssemblyP1.ResearchStatistics
import AssemblyP1.ResearchRecovery
import AssemblyP1.ResearchOrientedRigidity
import AssemblyP1.DNARefutations
import AssemblyP1.DNAReadModel

/-!
# The principal mathematical results of The Most Likely Genome

Read the theorem statements themselves: each exposes its quantifiers,
assumptions, candidate domain and conclusion. No concrete witness belongs
to this interface.

Vocabulary:
* DNAGenome is a nonempty circular DNA genome.
* ReadSample S L n is n length-L reads generated at starts in S.
* R.HistoricallyBridged is historical matched-string coverage and
  repeat bridging, including shared endpoints.
* R.PlacementBridged uses the actual sampled starts instead.
* R.likelihood D is exact multinomial likelihood under D.
* readLaw D L is the uniform-start law of oriented reads.
* PrimitiveP2 D L means primitive and satisfying both maximal-repeat bounds.
* IsRotation D S means equality up to circular rotation.

The molecule predicates use the canonical reverse-complement quotient
proved faithful in DNAMolecules.lean. The statistical model uses readStream
for the iid law, readLikelihood for the exact likelihood of an observed
multiset, and GenomeClass for genomes modulo rotation.

These are mathematical vocabulary, not aliases for whole theorem statements.
General-alphabet results and technical lemmas remain in the imported library.
-/

namespace AssemblyP1.Headlines

open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchStatistics
open ResearchRecovery ResearchOrientedRigidity ExactReadLikelihood
open DNAReadModel DNAMolecules
open FiniteReadRecovery FiniteReadRecoveryGenome
open Filter MeasureTheory IidStreamMeasure
open scoped Classical BigOperators Topology

/-! ## Finite-read questions -/

/-- Historical bridging does not guarantee exact maximum likelihood. -/
theorem original_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood S) := by
  intro h
  apply ResearchAnswers.historical_conjecture_false
  intro S L n R hv hb
  exact h S L n R hv.1 hv.2.1 hv.2.2 hb

/-- Knowing the true genome length does not restore the guarantee. -/
theorem known_length_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) := by
  intro h
  apply ResearchAnswers.historical_known_length_conjecture_false
  intro S L n R hv hb
  exact h S L n R hv.1 hv.2.1 hv.2.2 hb

/-- Observing all true read types still does not restore the guarantee. -/
theorem complete_support_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      R.observed = readSupport S L →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) := by
  intro h
  apply ResearchAnswers.complete_historical_known_length_conjecture_false
  intro S L n R hv hb hs
  exact h S L n R hv.1 hv.2.1 hv.2.2 hb hs

/-- Nor does the guarantee hold if some true read types are unobserved. -/
theorem partial_support_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      R.observed ⊂ readSupport S L →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) := by
  intro h
  apply ResearchAnswers.partial_historical_known_length_conjecture_false
  intro S L n R hv hb hs
  exact h S L n R hv.1 hv.2.1 hv.2.2 hb hs

/-- The distinct product-binomial objective also fails at known length. -/
theorem known_length_binomial_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.binomialScore D ≤ R.binomialScore S) := by
  intro h
  apply ResearchAnswers.historical_known_length_binomial_conjecture_false
  intro S L n R hv hb
  exact h S L n R hv.1 hv.2.1 hv.2.2 hb

/-- Requiring both genomes to spell spanning walks in the raw positive-overlap
graph is insufficient. This is not the transitive-reduced graph model. -/
theorem raw_overlap_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      RawOverlapCandidate R S →
      ∀ D : DNAGenome, D.len = S.len → RawOverlapCandidate R D →
        R.likelihood D ≤ R.likelihood S) := by
  intro h
  apply ResearchAnswers.historical_raw_overlap_conjecture_false
  intro S L n R hv hb hs
  exact h S L n R hv.1 hv.2.1 hv.2.2 hb hs

/-- Actual-placement bridging does not guarantee exact ML at known length. -/
theorem placement_known_length_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.PlacementBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) := by
  intro h
  apply DNARefutations.Placement.exact_conjecture_false
  intro S L n R hv hb
  exact h S L n R hv.1 hv.2.1 hv.2.2 hb

/-- The fixed-reference binomial objective has no such placement guarantee. -/
theorem placement_binomial_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.PlacementBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.binomialScore D ≤ R.binomialScore S) := by
  intro h
  apply DNARefutations.Placement.binomial_conjecture_false
  intro S L n R hv hb
  exact h S L n R hv.1 hv.2.1 hv.2.2 hb

/-- Historical matched-string and actual-placement bridging are incomparable. -/
theorem bridging_predicates_incomparable :
    (¬ ∀ (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n →
      R.HistoricallyBridged → R.PlacementBridged) ∧
    (¬ ∀ (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n →
      R.PlacementBridged → R.HistoricallyBridged) := by
  constructor
  · intro h
    apply ResearchAnswers.historical_does_not_imply_placement
    intro S L n R hv hb
    exact h S L n R hv.1 hv.2.1 hv.2.2 hb
  · intro h
    apply ResearchAnswers.placement_does_not_imply_historical
    intro S L n R hv hb
    exact h S L n R hv.1 hv.2.1 hv.2.2 hb

/-- A same-length candidate containing exactly the observed read types must
be the truth up to rotation, and all true read types must have been observed. -/
theorem observed_only_recovery
    (S D : DNAGenome) (L n : ℕ) (R : ReadSample S L n)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hn : 0 < n)
    (hbridge : R.HistoricallyBridged)
    (hlen : D.len = S.len) (hsupport : readSupport D L = R.observed) :
    R.observed = readSupport S L ∧
    (∀ w, readCount D L w = readCount S L w) ∧ IsRotation D S :=
  ResearchAnswers.historical_observed_only_recovery DNA S L n R
    ⟨hL,hLG,hn⟩ hbridge D hlen hsupport

/-- A connected observed full-overlap graph already forces complete support. -/
theorem historical_connected_support_complete
    (S : DNAGenome) (L n : ℕ) (R : ReadSample S L n)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hn : 0 < n)
    (hbridge : R.HistoricallyBridged)
    (hconnected : ResearchAnswers.ObservedGraphConnected R) :
    R.observed = readSupport S L :=
  ResearchAnswers.historical_connected_support_complete R
    ⟨hL,hLG,hn⟩ hbridge hconnected

/-- The positive placement-based result in the source-oriented circuit model.
Both truth and competitor must be genuine candidates of the same graph. -/
theorem oriented_circuit_recovery
    (S D : DNAGenome) (L n : ℕ) (R : ReadSample S L n) (minimumOverlap : ℕ)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hn : 0 < n)
    (hbridge : R.PlacementBridged) (hlen : D.len = S.len)
    (hcandidates : CommonOrientedCircuitCandidates R D minimumOverlap) :
    (∀ w, readCount D L w = readCount S L w) ∧
    R.likelihood D = R.likelihood S ∧ R.binomialScore D = R.binomialScore S ∧
    IsRotation D S :=
  ResearchOrientedRigidity.placement_circuit_recovery S L n R
    ⟨hL,hLG,hn⟩ hbridge D minimumOverlap hlen hcandidates

/-! ## Reverse-complement molecule observations -/

/-- Even requiring both same-length genomes to be genuine reduced-graph
circuits and to contain every observed molecule with its multiplicity does
not give an exact-ML guarantee. The DNA molecule model is fixed. -/
theorem molecule_per_occurrence_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      D.len = S.len →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      PerOccurrenceFeasible R S → PerOccurrenceFeasible R D →
      moleculeLikelihood R D ≤ moleculeLikelihood R S) := by
  intro h
  apply DNARefutations.HistoricalMolecule.exact_conjecture_false
  intro S D L n R hv hb
  exact h S D L n R hv.1 hv.2.1 hv.2.2 hb

/-- Historical bridging does not guarantee molecule ML with the original
per-vertex candidate restriction, even at the true length. -/
theorem molecule_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      D.len = S.len →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      moleculeLikelihood R D ≤ moleculeLikelihood R S) := by
  intro h
  apply molecule_per_occurrence_conjecture_false
  intro S D L n R hL hLG hn hb hl hs hd _ _
  exact h S D L n R hL hLG hn hb hl hs hd

/-- The strengthened same-length molecule guarantee also fails for the
fixed-reference binomial objective. -/
theorem molecule_per_occurrence_binomial_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      D.len = S.len →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      PerOccurrenceFeasible R S → PerOccurrenceFeasible R D →
      moleculeBinomialScore R D ≤ moleculeBinomialScore R S) := by
  intro h
  apply DNARefutations.HistoricalMolecule.binomial_conjecture_false
  intro S D L n R hv hb
  exact h S D L n R hv.1 hv.2.1 hv.2.2 hb

/-- The original per-vertex molecule condition also fails for the
fixed-reference binomial objective. -/
theorem molecule_binomial_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.HistoricallyBridged →
      D.len = S.len →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      moleculeBinomialScore R D ≤ moleculeBinomialScore R S) := by
  intro h
  apply molecule_per_occurrence_binomial_conjecture_false
  intro S D L n R hL hLG hn hb hl hs hd _ _
  exact h S D L n R hL hLG hn hb hl hs hd

/-- Under actual-placement bridging, genuine molecule circuits of arbitrary
candidate length do not give an exact-ML guarantee either. -/
theorem variable_length_molecule_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.PlacementBridged →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      moleculeLikelihood R D ≤ moleculeLikelihood R S) := by
  intro h
  apply DNARefutations.VariableMolecule.exact_conjecture_false
  intro S D L n R hv hb
  exact h S D L n R hv.1 hv.2.1 hv.2.2 hb

/-- The variable-length binomial guarantee fails even for competitors
whose class probabilities belong to its fixed-reference domain. -/
theorem variable_length_molecule_binomial_conjecture_false :
    ¬ (∀ (S D : DNAGenome) (L n : ℕ) (R : ReadSample S L n),
      2 ≤ L → L ≤ S.len → 0 < n → R.PlacementBridged →
      MoleculeCircuitCandidate R S → MoleculeCircuitCandidate R D →
      MoleculeBinomialDomain S D L →
      moleculeBinomialScore R D ≤ moleculeBinomialScore R S) := by
  intro h
  apply DNARefutations.VariableMolecule.binomial_conjecture_false
  intro S D L n R hv hb
  exact h S D L n R hv.1 hv.2.1 hv.2.2 hb

/-! ## Population likelihood and identifiability -/

/-- Population expected log likelihood is always maximized by the truth. -/
theorem population_truth_maximizes (S D : DNAGenome) (L : ℕ) :
    populationLikelihood S D L ≤ populationLikelihood S S L :=
  ResearchPopulation.truth_maximizes_population_likelihood S D L

/-- A population tie is exactly equality of the underlying read laws. -/
theorem population_tie_iff_same_read_law (S D : DNAGenome) (L : ℕ) :
    populationLikelihood S D L = populationLikelihood S S L ↔
      readLaw D L = readLaw S L :=
  ResearchPopulation.population_tie_iff_same_read_law S D L

/-- Primitive P2 genomes are uniquely optimal up to rotation. -/
theorem primitive_p2_population_theorem (S D : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hD : PrimitiveP2 D L) :
    populationLikelihood S D L ≤ populationLikelihood S S L ∧
    (populationLikelihood S D L = populationLikelihood S S L → IsRotation D S) :=
  ResearchPopulation.primitive_p2_population_uniqueness DNA S L hL hS D hD

/-- With a primitive P2 truth, candidates shorter than twice its length are
identifiable without requiring them to be primitive or P2. -/
theorem one_sided_length_theorem (S D : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hlen : D.len < 2*S.len)
    (hsame : readLaw S L = readLaw D L) :
    IsRotation D S :=
  ResearchPopulation.one_sided_length_identifiability DNA S L hL hS D hlen hsame

/-- The factor-two boundary is exact: every genome has a distinct longer
genome with identical read distribution. -/
theorem doubled_length_nonidentifiability (S : DNAGenome) (L : ℕ) :
    ∃ D : DNAGenome, D.len = 2*S.len ∧
      readLaw S L = readLaw D L ∧ ¬ IsRotation D S :=
  ResearchPopulation.doubled_length_nonidentifiability S L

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

/-! ## Length-regularized reconstruction -/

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

end AssemblyP1.Headlines
