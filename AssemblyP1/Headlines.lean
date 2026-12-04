import AssemblyP1.ResearchRecovery
import AssemblyP1.ResearchMolecules
import AssemblyP1.ResearchOrientedRigidity
import AssemblyP1.ResearchAnswers
import AssemblyP1.ResearchPopulation
import AssemblyP1.ResearchStatistics
import AssemblyP1.FixedLengthExactCounterexample
import AssemblyP1.FixedLengthBinomialCounterexample
import AssemblyP1.Issue94Complete
import AssemblyP1.SameLength62Uniqueness
import AssemblyP1.PrimitiveP2FiniteClass
import AssemblyP1.PrimitiveP2UniformSeparation
import AssemblyP1.FiniteBayesDecision
import AssemblyP1.ExactReadLikelihoodAdapters
import AssemblyP1.HistoricalOrientedWitnesses
import AssemblyP1.ConceptualBranching
import AssemblyP1.ConceptualTypeBound
import AssemblyP1.ConceptualReadLaw
import AssemblyP1.ConceptualIidLaw

/-!
# Paper headline theorem contracts

Start with ResearchQuestions.lean and ResearchAnswers.lean for the general
finite conjectures and their explicit answers, and ResearchPopulation.lean
for population identifiability. ResearchStatistics.lean gives the exact
multinomial probability and limit statements. The older names below remain compatibility
entry points for concrete certificates and technical endpoints.\nResearchRecovery.lean gives finite and whole-class genome recovery and\napproximate likelihood consistency. ResearchMolecules.lean gives the\nreverse-complement circuit refutations, with a faithful molecule encoding.\nResearchOrientedRigidity.lean gives the positive source-oriented circuit result.

The following named wrappers refer *only* to fully kernel-checked existing
Lean theorem endpoints, without altering their hypotheses or conclusions.
Source-faithful modeling assumptions are part of the statements. Paper-only
historical equivalences, conditional source facts, and numerical experiments
are NOT silently promoted to Lean theorems here.

All exact and binomial witness objectives are now bridged to the
shared uniform-start circular-read interface in
ExactReadLikelihoodAdapters.lean. The two objectives remain distinct.
-/

namespace AssemblyP1.Headlines

open ResearchQuestions

/-- The original deterministic historical oriented exact-ML question. -/
theorem original_conjecture_false :
    ¬ HistoricalBridgingImpliesML (Fin 4) :=
  ResearchAnswers.historical_conjecture_false

/-- The same question with known true genome length. -/
theorem known_length_conjecture_false :
    ¬ HistoricalBridgingImpliesKnownLengthML (Fin 4) :=
  ResearchAnswers.historical_known_length_conjecture_false

/-- The positive observed-only known-length formulation. -/
theorem observed_only_recovery (α : Type) [Fintype α] [DecidableEq α] :
    HistoricalObservedOnlyRecovery α :=
  ResearchAnswers.historical_observed_only_recovery α

/-- Historical bridging and placement bridging are different propositions. -/
theorem bridging_predicates_incomparable :
    ¬ HistoricalImpliesPlacement (Fin 4) ∧ ¬ PlacementImpliesHistorical (Fin 4) :=
  ResearchAnswers.historical_and_placement_incomparable

/-- The population question in the oriented primitive-P2 class. -/
theorem primitive_p2_population_theorem (α : Type) [Fintype α] [DecidableEq α] :
    ResearchPopulation.PrimitiveP2PopulationUniqueness α :=
  ResearchPopulation.primitive_p2_population_uniqueness α

/-- Identifiability below twice the true length, without structural restrictions on competitors. -/
theorem one_sided_length_theorem (α : Type) [Fintype α] [DecidableEq α] :
    ResearchPopulation.OneSidedLengthIdentifiability α :=
  ResearchPopulation.one_sided_length_identifiability α

/-- The positive placement-based result in the actual source-oriented circuit model. -/
theorem oriented_circuit_recovery (α : Type) [Fintype α] [DecidableEq α] :
    ResearchOrientedRigidity.PlacementCircuitRecovery α :=
  ResearchOrientedRigidity.placement_circuit_recovery

/-- Reverse-complement molecules do not rescue same-length ML maximality. -/
theorem molecule_conjecture_false : ¬ ResearchMolecules.HistoricalMoleculeImpliesML :=
  ResearchMolecules.historical_molecule_conjecture_false

/-- Even the extra per-occurrence restriction does not rescue molecule ML. -/
theorem molecule_per_occurrence_conjecture_false :
    ¬ ResearchMolecules.HistoricalMoleculePerOccurrenceImpliesML :=
  ResearchMolecules.historical_molecule_per_occurrence_conjecture_false

/-- The realized read placements obey the full source-faithful information
predicate, yet the true fixed-length genome is not an exact-ML maximizer. -/
theorem exact_finite_sample_counterexample :
    SourceFaithfulIs.InformationFeasible
      FixedLengthExactCounterexample.truthGenome 3
      FixedLengthExactCounterexample.readStarts ∧
      ¬ FixedLengthExactCounterexample.IsMaximumLikelihoodFixedLength
        FixedLengthExactCounterexample.truth :=
  FixedLengthExactCounterexample.fixed_length_exact_counterexample

/-- Same source-faithful information predicate, but the fixed-external-length
product-binomial surrogate rather than the exact multinomial likelihood. -/
theorem binomial_finite_sample_counterexample :
    SourceFaithfulIs.InformationFeasible
      FixedLengthBinomialCounterexample.truthGenome 3
      FixedLengthBinomialCounterexample.readStarts ∧
      ¬ FixedLengthBinomialCounterexample.IsMaximumLikelihoodFixedLength
        FixedLengthBinomialCounterexample.truth :=
  FixedLengthBinomialCounterexample.fixed_length_binomial_counterexample

/-- The oriented primitive-P2 population uniqueness theorem, with candidate
admissibility included in the actual quantified endpoint statement. -/
abbrev population_unique_among_P2 := @Issue94Complete.population_unique_ML

/-- The proved same-length oriented support+bridging uniqueness endpoint;
the extra truth-candidacy hypothesis remains visible in its full type. -/
abbrev restricted_same_length_uniqueness :=
  @SameLength62Uniqueness.unique_62_maximizer_up_to_rotation

/-- A finite MAP decision is optimal under the stated joint scoring law. -/
abbrev finite_MAP_optimal :=
  @FiniteBayesDecision.pointwise_MAP_optimal

/-- A pointwise MAP rule also dominates all normalized randomized rules. -/
abbrev randomized_MAP_optimal :=
  @FiniteBayesDecision.pointwise_MAP_optimal_randomized

/-- Uniform primitive-P2 exact-ML error upper bound, including its
explicit dependence on the read count and finite candidate universe. -/
abbrev primitiveP2_exponential_error_bound :=
  @PrimitiveP2UniformSeparation.primitiveP2_exponential_error_bound

/-- The eventual finite-read primitive-P2 confidence theorem. -/
abbrev primitiveP2_ML_confidence :=
  @PrimitiveP2FiniteClass.all_primitiveP2_ML_confidence

/-- The exact witness is wrong-scoring under the common exact model. -/
abbrev canonical_exact_counterexample :=
  @ExactReadLikelihoodAdapters.Exact.shared_counterexample

/-- The product-binomial witness is wrong-scoring under the common surrogate. -/
abbrev canonical_binomial_counterexample :=
  @ExactReadLikelihoodAdapters.Binomial.shared_counterexample

/-- Known-length historical oriented counterexample, complete truth support. -/
abbrev historical_oriented_complete_counterexample :=
  @HistoricalOrientedWitnesses.Complete.counterexample

/-- Known-length historical oriented counterexample, partial truth support. -/
abbrev historical_oriented_partial_counterexample :=
  @HistoricalOrientedWitnesses.Partial.counterexample

/-- Fixed-length error on the historical bridging event, without enumerating genomes. -/
abbrev historical_fixed_length_error_bound :=
  @ConceptualTypeBound.historical_fixed_length_type_bound

/-- Strict unrestricted ML failure despite historical bridging, with probability tending to one. -/
abbrev joint_bridging_and_unrestricted_failure :=
  @ConceptualBranching.bridging_and_failure_tendsto_one

/-- A uniform-prior likelihood decision dominates the external overlap certificate on average. -/
abbrev uniform_prior_certificate :=
  @ConceptualRecovery.uniform_likelihood_certificate

/-- Deterministic read-law consistency given empirical convergence. -/
abbrev approximate_read_law_consistency :=
  @ConceptualReadLaw.approximate_law_consistency

/-- Almost-sure read-law convergence of sublinear-log-regret candidates. -/
abbrev iid_approximate_read_law_consistency :=
  @ConceptualIidLaw.ae_log_regret_consistency

end AssemblyP1.Headlines
