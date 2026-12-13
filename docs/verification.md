# White-paper verification index

For the short scientific answer, start with [MainResults.lean](../AssemblyP1/MainResults.lean) and [the problem and answer](open-problem.md). Its explicit statements call the authoritative endpoints in the extended index, [Headlines.lean](../AssemblyP1/Headlines.lean). Historical notes in the [archive](../archive/) may be superseded.

## Public observation and optimization vocabulary

[PublicReadModel.lean](../AssemblyP1/PublicReadModel.lean) defines the
readable public types used in both [MainResults.lean](../AssemblyP1/MainResults.lean)
and [Headlines.lean](../AssemblyP1/Headlines.lean):

- `ReadSample S L` is a nonempty realized sample with `R.size`,
  actual sampled starts and the invariant `R.size_pos : 0 < R.size`.
  Thus headline statements need no explicit positive-size hypothesis.
  `PossiblyEmptyReadSample S L` admits the empty experiment; its
  size-indexed technical counterpart is `ResearchQuestions.IndexedReadSample S L n`.
  Both representations have lossless conversions to the indexed type,
  and nonempty samples convert to and from positive-size members of
  the empty-inclusive type with proved round trips. Observed strings,
  bridging and exact likelihood use the original definitions.
- `Population S L` has exactly one inhabitant and its distribution is
  the truth's uniform-start law. `R.likelihood D` is the extended-real
  expected log likelihood, not a finite probability; `R.HistoricallyBridged`
  tests all possible true read types.
- `IsMaximizer`, `IsUniqueMaximizer`, `HasWrongCompetitor`, `HasMaximizer`,
  probability limits and almost-sure eventual events are reusable
  mathematical definitions, not aliases for entire theorem statements.
  Uniqueness is in the declared candidate type (rotation classes where
  indicated), and the almost-sure events use prefixes of the same iid
  stream. `AlmostSurelyValidAndEventually` also requires estimator
  validity at every prefix, including positive predictive mass for MAP.

The principal file begins with four finite-sample average-optimality
theorems. For clean and noisy reads, exact ML maximizes the probability
of exact reconstruction averaged over a uniform prior on a nonempty
finite family of rotation classes. The results cover both deterministic
and randomized algorithms.

The original-question section begins with `known_length_conjecture_false`.
Historical bridging does not guarantee likelihood maximality even at
the supplied correct length. The refutation also holds for primitive
truths when every true read type is observed
(`primitive_complete_support_conjecture_false`). `finite_version_true`
is the positive observed-only theorem (likelihood equality and rotation
when a same-length candidate exists).

The population section distinguishes maximality from two uniqueness regimes:
`population_version_true` answers the bridged formulation;
`population_version_true_without_bridging` is the stronger unconditional
Gibbs inequality. `population_version_unique` states that at the known
correct length, every nonrotation has strictly lower population
likelihood under historical bridging, even for periodic truths.
`population_version_unique_bounded_length` retains the broader
candidate length window below twice the truth's length, with the
additional primitivity assumption. The first two theorems assert
maximality, not uniqueness or finite-sample consistency.
`doubled_length_nonidentifiability` exhibits an equal-likelihood
nonrotation at twice the truth length for every truth.
`same_length_population_nonidentifiability` establishes that even two
primitive, equal-length genomes can tie without bridging, using the
kernel-checked [AACAG/AAGAC example](../AssemblyP1/SameLengthPopulationExample.lean).
Equal population likelihood here is equivalent to equal read laws, so
no estimator based only on the reads can distinguish both truths
reliably; no assumption about the estimator's tie-breaking is needed.
`primitive_p2_population_theorem` retains the alternative restriction
to primitive P2 competitors instead of a supplied length ceiling.

`decay_rate` uses `ProbabilityOf r from R that ...` to bind a randomly
drawn nonempty `ReadSample`. It denotes a probability sequence whose
index `n` means `n+1` actual reads. `.TendsToOneExponentially` means
the failure probability is bounded by a constant times exp(-c m)
for some positive c, with m the actual sample size.
The bound is unconditional on realized bridging, for each fixed
same-length competitor (rotation counts as success); full-support
historical bridging suffices, without primitivity. The product law
of sampled starts is transported to the existing iid read-string law.

The kernel-checked exact criterion, `population_version_unique_iff_identifiable` and
`decay_rate_iff_identifiable`, removes the bridging and
primitivity assumptions at known length. A singleton fibre is equivalent
to strict population preference and simultaneous exponential strict
recovery. `same_length_nonidentifiability_persists` proves a fixed wrong tie
on every sample when the fibre is ambiguous; `KnownLengthIdentifiability.zero_of_nonidentifiable`
proves the strict-success probability is identically zero. The proof
uses the actual rotation quotient, the full finite same-length candidate
set, and one common affinity bound chosen before sample size.
`same_length_population_identifiability_without_bridging` and its
[general witness family](../AssemblyP1/UnbridgeableIdentifiability.lean)
show that bridging is not necessary even for primitive genomes, for every
read length L ≥ 2 and genome length G ≥ L+2. The
witness has a maximal triple repeat and a positive-probability finite
sample that strictly prefers the truth to every nonrotation.
The independent [small-genome census](../scripts/verify_known_length_identifiability.py)
checks 3,732 primitive truth/read-length cases (binary lengths 2–12,
ternary lengths 2–7, read lengths 2–4 bounded by genome length):
1,037 P2 singleton cases, 698 non-P2 singleton cases, and 1,997
non-P2 ambiguous cases. All same-length candidate rotation classes,
including periodic ones, contribute to the fibre counts. These counts
are bounded computational evidence, not the proof of the criterion.

The [structural length criteria](../AssemblyP1/StructuralLengthIdentifiability.lean)
give the shortest compatible length G/g, using divided Eulerian spelling
and the gcd-one spectrum ray. The exact bounded-length test is N = 1, primitive truth, and B < 2G
(assuming B ≥ G and L ≥ 2); the MAP test is N = 1 and primitive truth.
Within a singleton fibre, g = 1 is equivalent to primitivity. The
public singleton_gcd_iff_primitive, bounded_length_primitive_criterion,
and geometric_prior_primitive_criterion theorems give the simplified tests.
These are linked in the main text and ledger through
shortest_same_law_length, bounded_length_structural_criterion,
geometric_prior_structural_criterion and geometric_prior_iff_bounded_at_truth.
The exact graph-factorial count and singleton criterion are also promoted
to MainResults.lean. Classical BEST and Burnside ingredients remain
attributed; no blanket claim of priority is made for the counting method.

The [exact length and prior criteria](../AssemblyP1/ExactLengthCriteria.lean)
extend the singleton-fibre theorem to any finite ceiling and to
unrestricted geometric-prior MAP. The public results are
bounded_length_population_unique_iff_identifiable,
bounded_length_decay_iff_identifiable,
bounded_length_recovery_iff_identifiable and
geometric_prior_recovery_iff_identifiable. These compare actual read
laws and prove both directions, with no bridging or primitivity
assumptions. Bounded strong consistency and geometric-prior consistency
refer to the actual rotation quotient and iid stream. The latter
requires a unique shortest law-equivalent class and a proper
geometric prior, rather than just population maximality. The
run_identifiable_below_double lemma gives the unbridgeable witness
family; map_iff_bounded_at_truth identifies the exact equivalence
between eventual MAP and ML with ceiling equal to the true length.

The known- and bounded-length statistical theorems connect these
observations to recovery at increasing sample size. Then the unified
theorem extends to all four regimes, including the
unrestricted case where branching causes strict finite-sample failure
with probability tending to one despite population maximality. The
positive placement-based `oriented_circuit_recovery`, the detailed
`observed_only_recovery` and the rational potential certificate remain
in Headlines.lean; all quantitative bounds, attainment clauses and
almost-sure hypotheses are retained.

The `n` index remains in the technical library and in statistical
theorems where the sample size is a prescribed experimental parameter.
The supremum, attainment and two molecule likelihood transport statements
retain their zero-read scope via `PossiblyEmptyReadSample`.
Arbitrary observed tuples in the potential certificate are not silently
restricted to samples generated by the candidate genome.

The [compatibility audit](../archive/research/public-interface-compatibility-20261205.lean)
reconstructs all 30 changed original headline types from the revised
interface, including the fully unfolded unified theorem. It is a
regression certificate, not a second reader-facing theorem index.

## Unified historical recovery theorem (December 5, 2026)

[HistoricalCompleteSupport.lean](../AssemblyP1/HistoricalCompleteSupport.lean)
proves the complete-support equivalence for primitive circular genomes
with 2 ≤ L ≤ G. The forward direction uses the historical literal
triple condition and strict interleaving. For the reverse direction,
the existing primitive-P2 overlap multiplicity cap excludes every
literal long triple, and also excludes two long interleaved pairs
sharing a middle start: their three distinct starts would spell
the same (L−1)-window. All short repeat copies are bridged by the
read immediately preceding them, including across the origin.
The proof does not change either predicate.

The public DNA headline **historical_full_support_iff_p2** exposes
this equivalence. **primitive_nonbranching_iff_no_repeated_overlap**
identifies the graph dichotomy with repeat structure for primitive
truths. **primitive_complete_support_conjecture_false** strengthens
the existing complete-support witness to the primitive class.

**historical_bridgeable_likelihood_recovery** combines the fixed-truth
bridging-complement and known-length joint-error bounds, bounded-length
attainment, exponential error and eventual unique ML, unrestricted truth
maximality dichotomy expressed directly through distinct overlap windows,
joint strict failure, and geometric-prior attainment and eventual unique
MAP on the actual infinite iid stream. Its assumptions are a primitive
DNA truth, historical read lengths, and historical bridging of its
complete support. The existential finite refutation, unrestricted non-attainment and power-tie
claims are separately linked to their own endpoints. No
uniform growing-genome threshold claim follows. Historical bridging
is not a filter available to the estimator.

The manuscript now leads with this theorem, organizes the body by
candidate universe, and separates fixed-truth limits from the
growing-genome threshold in its answer map. Alternative placement
predicates, historical flow assumptions, P2-competitor rate refinements,
and lengthy auxiliary proofs remain in appendices. The owner-approved
abstract is unchanged. An independent bounded enumeration is in
[scripts/verify_full_support_bridging_p2.py](../scripts/verify_full_support_bridging_p2.py):
915 primitive rotation classes (binary through length 11 and ternary
through 7), 2,727 admissible genome/read-length cases for L = 2–4,
zero mismatches. This is a regression check, not the proof.

## Reader entry points: explicit headline statements and shared read models

- [Headlines.lean](../AssemblyP1/Headlines.lean) is the extended theorem index. The fixed-DNA theorem signatures expose the hypotheses and conclusion
  directly, rather than naming a whole conjecture or concrete witness.
- [DNAReadModel.lean](../AssemblyP1/DNAReadModel.lean) supplies the common
  likelihood, iid read stream, primitive-P2 length bound and competing laws,
  and actual genome-to-rotation-class adapter. The geometric posterior
  consistency theorem is instantiated on the actual public genome type.
- [DNAMolecules.lean](../AssemblyP1/DNAMolecules.lean) defines a single
  canonical reverse-complement encoding, proved faithful for every read
  length; the observed graph contains precisely the distinct observed
  molecules. [DNARefutations.lean](../AssemblyP1/DNARefutations.lean) checks
  the placement and molecule refutations in that same full DNA model.
  Concrete certificates are deliberately not exported as headline theorems.

- [PhysicalFlowML.lean](../AssemblyP1/PhysicalFlowML.lean) proves exact
  equality of length-spectrum images for circular genomes supported on the
  canonical vertices and connected nonempty integral balanced flows in
  the raw tagged full-overlap physical-orbit graph. It transports any
  length-spectrum-dependent objective and constraint. Supporting modules:
  [BidirectedWeightedEuler](../AssemblyP1/BidirectedWeightedEuler.lean),
  [PhysicalUnitOverlap](../AssemblyP1/PhysicalUnitOverlap.lean),
  [PhysicalOrbitFullOverlap](../AssemblyP1/PhysicalOrbitFullOverlap.lean),
  [PhysicalOrbitGraph](../AssemblyP1/PhysicalOrbitGraph.lean),
  [PhysicalWalkFlow](../AssemblyP1/PhysicalWalkFlow.lean),
  and [PhysicalGenomeFlow](../AssemblyP1/PhysicalGenomeFlow.lean).
  The result is not a general correspondence for MB09 shorter overlaps,
  transitive reduction, disconnected flow, or half-integral relaxation.
- [PhysicalReducedGraph.lean](../AssemblyP1/PhysicalReducedGraph.lean)
  proves closure of the actual tagged spelling-reduced graph under physical
  reversal for every proper overlap length above the threshold.
  [PhysicalReducedRealization.lean](../AssemblyP1/PhysicalReducedRealization.lean)
  composes signed Euler realization, circular spelling and the observed
  molecule occurrence identity into a single-genome realization with exact
  extension length, observed counts and exact multinomial likelihood.
  The theorem is one-way; unobserved genomic windows need not have zero
  multiplicity. It is not a general converse or a transfer of the all-class
  product-binomial score.
- [MoleculeLawTransport.lean](../AssemblyP1/MoleculeLawTransport.lean)
  proves exact molecule likelihood is the probability of the iid
  canonical count-vector event, and population ties are precisely
  equal normalized molecule laws.
- [DNABoundedReadModel.lean](../AssemblyP1/DNABoundedReadModel.lean)
  supplies the exact class likelihood (proved equal to the genome likelihood),
  bounded candidate family, attainment, exponential error bound and almost-sure
  unique recovery on actual DNA reads.
- [DNAReadNonmonotonicity.lean](../AssemblyP1/DNAReadNonmonotonicity.lean)
  proves finite-read success is not monotone over the full DNA alphabet.
- [StrandCollapsedIdentifiability.lean](../AssemblyP1/StrandCollapsedIdentifiability.lean)
  proves the full all-read-length primitive-P2 ambiguity construction.
  Its normalized observation law is now linked to the exact canonical
  likelihood and to the connected integral raw full-overlap image;
  the general historical physical circuit model remains distinct.
- [DNAVariableLengthFamily.lean](../AssemblyP1/DNAVariableLengthFamily.lean)
  proves the entire variable-length family for every additional sample count,
  with exact ratios, complete bridging, empirical-law attainment, and the
  nonunique maximum at zero excess. [FullOverlapSpelling.lean](../AssemblyP1/FullOverlapSpelling.lean)
  proves that a genome whose support is exactly observed admits a genuine
  spanning unit-advance raw overlap spelling.
- [ResearchQuestions.lean](../AssemblyP1/ResearchQuestions.lean) states the
  general deterministic conjectures and positive observed-only formulation.
  A sample contains actual truth start positions, and the read tuple, observed
  support and placement set are derived from that same sample.
- [ResearchAnswers.lean](../AssemblyP1/ResearchAnswers.lean) proves or negates
  those propositions directly. The concrete witnesses are supporting
  certificates. It also verifies full historical/placement incomparability.
- [ResearchPopulation.lean](../AssemblyP1/ResearchPopulation.lean) states and
  proves population uniqueness and one-sided identifiability using actual
  circular genomes and their uniform-start read laws.
- [ResearchStatistics.lean](../AssemblyP1/ResearchStatistics.lean) states
  probability bounds on the actual uniform-start genome law, with exact
  multinomial comparisons. Both the joint and conditional known-length
  bounds (including the exponential simplification) and the unrestricted
  failure rate and limit are proved directly.
- [ResearchRecovery.lean](../AssemblyP1/ResearchRecovery.lean) proves finite
  genome-family recovery, almost-sure strict likelihood superiority over
  identifiable alternatives, full primitive-P2 recovery and uniform rates,
  and convergence of approximately optimal genome read laws.
- [ResearchOrientedRigidity.lean](../AssemblyP1/ResearchOrientedRigidity.lean)
  proves positive mass-G circulation rigidity and source-oriented circuit
  recovery (both candidates on the actual observed graph, spectrum and both
  likelihood equalities, and rotation).
- [ResearchMolecules.lean](../AssemblyP1/ResearchMolecules.lean) states and
  refutes the general reverse-complement full-overlap molecule conjectures,
  including both exact multinomial and fixed-N objectives and the stronger
  per-occurrence premise. The encoding and candidate's own walk flow are
  checked; both historical witnesses now satisfy the shared-endpoint predicate.
- [ExactReadLikelihood.lean](../AssemblyP1/ExactReadLikelihood.lean) defines
  uniform-start oriented circular read probabilities, an exact multinomial
  score, and a SEPARATE fixed-reference-length binomial surrogate.
- [ExactReadLikelihoodAdapters.lean](../AssemblyP1/ExactReadLikelihoodAdapters.lean)
  proves pointwise equality of the old exact and binomial witness scores to
  their matching shared objectives for every candidate. It also proves
  correspondences for the Issue209EAudit score and both oriented rigidity
  and variable-length witness windows.
- [Legacy/reachability audit](../archive/research/notes/likelihood-model-and-archive-audit.md) records
  the observational model boundary and intentionally preserved historical
  root-level artifacts excluded from the Lean library glob.

Neither the exact nor the binomial definition asserts equivalence to the
reverse-complement molecule law or the historical bidirected physical flow
domain, whose admissible candidates and objectives are distinct.



This is the **claim → exact formal endpoint → independent check** index for
[*The Most Likely Genome*](../paper/main.tex). Its role is to keep the research
paper readable while preserving verifiable proof provenance in the repository.
This index names source files and declarations that exist in this repository;
where a claim has no dedicated script, we do not invent one.

## How to reproduce

Use the pinned Lean/Mathlib toolchain at the repository root:

~~~sh
lake build
lake env lean AssemblyP1/Issue94Complete.lean
lake env lean AssemblyP1/PrimitiveP2FiniteClassAudit.lean
python3 scripts/verify_247c_historical_witnesses.py
python3 scripts/verify_nonmonotonicity_witness_281.py
sh paper/build.sh
~~~

The Lean commands compile/check the imported proofs, with axiom audits in the
named sources. The Python verifiers independently recompute selected finite
certificates and are **not** replacements for Lean proofs. The paper build uses
the pinned Guix/TeX environment described in
[paper/README.md](../paper/README.md). Historical-source correspondence,
and an external reconstruction premise, are not established by running these
commands.

Module-relative identifiers below must be read in the linked Lean file's
namespace. In the conditional-posterior row, **eventJoint** belongs to the
**ConditionalIdentifiability** namespace, while **ReadModel.conditional_posterior_eq_one**
and **ReadModel.constrained_MAP_mem_orbit** are theorem names inside it.
The complete population theorem is fully qualified below.
Click the source to inspect the exact hypotheses.

## Primary claims and evidence

| Claim | Exact Lean endpoint or source | Independent check / caveat |
| --- | --- | --- |
| Clean-read ML maximizes uniform-prior average exact reconstruction success | [MainResults.lean](../AssemblyP1/MainResults.lean): **maximum_likelihood_optimal**, **maximum_likelihood_optimal_randomized** | Uniform prior on any nonempty finite family of actual DNA rotation classes; any finite read count; exact reconstruction loss; ML attains the exact multiset likelihood. |
| Noisy-read ML maximizes uniform-prior average exact reconstruction success | [MainResults.lean](../AssemblyP1/MainResults.lean): **noisy_maximum_likelihood_optimal**, **noisy_maximum_likelihood_optimal_randomized** | Same assumptions, with known symmetric mismatch rate in [0,1], even 3/4. [GenomeAverageOptimality.lean](../AssemblyP1/GenomeAverageOptimality.lean) verifies class-law normalization, the joint probability mass, the clean/noisy likelihood adapters, and dominance for every exact maximizer. Classical specialization; not a new decision theorem. |
| MAP maximizes prior-average exact reconstruction success, deterministic and randomized | [FiniteBayesDecision.lean](../AssemblyP1/FiniteBayesDecision.lean): **chooseMAP_optimal**, **chooseMAP_optimal_randomized**, **finite_iid_MAP_optimal** | Standard finite-model Bayes theorem, not per-truth ML optimality |
| Uniform-prior ML average success at least that of a certified overlap decoder | [ConceptualRecovery.lean](../AssemblyP1/ConceptualRecovery.lean): **uniform_likelihood_certificate**, **uniform_likelihood_randomized_certificate** | Conditional kernel-checked: decoder correctness on the certificate is an external premise. Uniform weight on the hypothesis classes, not literal strings. |
| Fixed-length historical bridging and wrong-candidate likelihood probability | [ResearchStatistics.lean](../AssemblyP1/ResearchStatistics.lean): **known_length_bridging_error_bound**, **conditional_known_length_bridging_error_bound** | Kernel-checked exact multinomial joint and conditional bounds, including exponential simplification; ties included. Conditioning requires positive bridging probability. [Exact finite example](../scripts/verify_conceptual_fixed_length.py). |
| Joint historical bridging and strict unrestricted likelihood failure | [ResearchStatistics.lean](../AssemblyP1/ResearchStatistics.lean): **bridging_and_unrestricted_failure_rate**, **bridging_and_unrestricted_failure** | Kernel-checked for fixed branching truth with full-support historical feasibility. Does not assume an attained optimum. |
| Approximate ML read-law consistency | [ConceptualReadLaw.lean](../AssemblyP1/ConceptualReadLaw.lean): **approximate_law_consistency**; [ConceptualIidLaw.lean](../AssemblyP1/ConceptualIidLaw.lean): **ae_empirical_convergence**, **ae_log_regret_consistency** | Kernel-checked on the infinite iid stream with sublinear log regret, positive observed candidate mass, and valid probability laws. The paper gives the measurable approximate-selection construction. |
| Tiny explicit iid Bayes/MAP check at n=0 and n=1 | [FiniteBayesTwoHypothesisWitness.lean](../AssemblyP1/FiniteBayesTwoHypothesisWitness.lean): **prior_normalized**, **readPmf_normalized**, **empty_policy_optimal**, **one_read_policy_optimal**, **empty_success_eq_half**, **one_read_success_eq_half** | Uniform prior on two candidates and a fair binary read law identical under both candidates; explicit tie policy; didactic finite instance, not a replacement for the general theorem |
| Finite Bayes/MAP optimality certificate (necessary and sufficient), tie witness, posterior-one boundary | [BayesOptimalityCertificate.lean](../AssemblyP1/BayesOptimalityCertificate.lean): **pointwiseMAP_iff_bayesOptimal**, **bayesOptimal_imp_pointwiseMAP**, **not_pointwiseMAP_imp_strict_loss**, **TieWitness.both_optimal**, **pointwiseMAP_forces_strictMax**, **posterior_eq_one_iff_singleton_support**, **orbit_posterior_eq_one_iff_singleton_support** | [BayesOptimalityCertificateAudit.lean](../AssemblyP1/BayesOptimalityCertificateAudit.lean); [exact verifier](../scripts/verify_269_bayes_optimality_certificate.py). Deterministic policies over arbitrary real joint mass; the tie witness shows optimality does not force a unique rule; posterior-one boundary needs nonnegative mass and positive predictive mass; not per-truth optimality |
| Uniform-orbit-prior ML/MAP equivalence | [GenomeOrbitAdapter.lean](../AssemblyP1/GenomeOrbitAdapter.lean): **uniform_orbit_prior_ML** | Kernel-checked in the stated exact iid oriented model; uniformity is over rotation classes, not literal cyclic spellings. Uniform-start model remains a modeling assumption |
| Standalone model-level Bayes/MAP evaluator, with concrete witnesses | [FiniteMapOptimality.lean](../AssemblyP1/FiniteMapOptimality.lean): **bayes_optimality**, **map_beats_infallible_on_E**, **map_ne_ml_nonuniform**, **accuracy_deltaE**, **accuracy_deltaMap** | Explicit **Finset.exists_max_image**; exact `ℚ`; endpoint axioms `{propext, Classical.choice, Quot.sound}`; `leanchecker` clean |
| Optimal prior-average success is nondecreasing in sample size (`V_n ≤ V_{n+1}`), general and genome-rotation-class instances | [IidMapMonotonicity.lean](../AssemblyP1/IidMapMonotonicity.lean): **iid_map_success_monotone**; [BayesValueMonotonicity.lean](../AssemblyP1/BayesValueMonotonicity.lean): **bayesValue_succ_ge** (iterated **bayesValue_mono**); [GenomeOrbitAdapter.lean](../AssemblyP1/GenomeOrbitAdapter.lean): **orbit_map_success_monotone** | Kernel-checked; the `ignore extra observation` argument. Prior-averaged only: per-truth success can drop (see non-monotonicity row below) |
| Conditional event-restricted posterior and MAP (Question A) | [ConditionalIdentifiability.lean](../AssemblyP1/ConditionalIdentifiability.lean): **eventJoint**, **ReadModel.conditional_posterior_eq_one**, **ReadModel.constrained_MAP_mem_orbit** | Uses weights π(g)P_g(r)1_{F(g,r)} and **assumes** the external decoder-correctness/reconstruction interface. Not ordinary ML |
| End-to-end observed-only recovery | [ResearchAnswers.lean](../AssemblyP1/ResearchAnswers.lean): **historical_observed_only_recovery** | Full support, identical read multiplicities, rotation equivalence. Sample generated from truth; the source support subset is derived inside the proof. Candidate existence is not asserted. |
| Historical matched-string oriented same-length uniqueness | [HistoricalSupportFeasibility.lean](../AssemblyP1/HistoricalSupportFeasibility.lean): **historical_feasible_support**; [HistoricalObservedOnlyUniqueness.lean](../AssemblyP1/HistoricalObservedOnlyUniqueness.lean): **historical_observed_only_unique** | End-to-end kernel-checked; literal historical coverage and bridging, oriented data, equal length and exactly observed-only full-overlap support. No placement-feasibility implication. |
| General historical exact-ML conjectures (unrestricted, fixed length, complete/partial support, raw positive-overlap candidate restriction), and fixed-N binomial variant | [ResearchAnswers.lean](../AssemblyP1/ResearchAnswers.lean): **historical_conjecture_false**, **historical_known_length_conjecture_false**, **complete_historical_known_length_conjecture_false**, **partial_historical_known_length_conjecture_false**, **historical_raw_overlap_conjecture_false**, **historical_known_length_binomial_conjecture_false** | Direct negations of universally quantified [research propositions](../AssemblyP1/ResearchQuestions.lean). Actual generated read sample, valid read length, positive sample size, explicit objective and candidate domain. |
| Historical oriented same-length support-boundary counterexamples | [HistoricalOrientedWitnesses.lean](../AssemblyP1/HistoricalOrientedWitnesses.lean): **Complete.counterexample**, **Partial.counterexample**, each with **exact_ratio**, **binomial_ratio**, **truth_raw_spelling**, **competitor_raw_spelling** | Kernel-checked literal historical matched-string bridging (including shared-middle endpoints), observed tuples, exact and fixed-N binomial comparisons, complete/partial support, and raw positive-overlap spanning walk spellings; [independent verifier](../scripts/verify_historical_oriented_support_boundary.py) |
| Exact same-length spectrum realization and short-repeat rigidity | [Headlines.lean](../AssemblyP1/Headlines.lean): **same_length_spectrum_realization**, **same_length_short_repeat_rigidity** | Kernel-checked in both directions for realization; short-repeat rigidity with complete support equality and equal length. |
| Reconstruction-certificate singleton | [Headlines.lean](../AssemblyP1/Headlines.lean): **historical_certificate_class_unique** | Conditional kernel-checked inference from externally correct deterministic read-only decoder; no claim to verify Not-So-Greedy itself. |
| Positive same-length oriented complete-spectrum circulation rigidity | [OrientedFinalRigidity.lean](../AssemblyP1/OrientedFinalRigidity.lean): **oriented_same_length_spectrum_rigidity**; [OrientedRigidity.lean](../AssemblyP1/OrientedRigidity.lean): **rigidity_same_spectrum** | [Oriented support script](../scripts/verify_oriented_se62_rigidity.py). Same total length and full-overlap support |
| No strict same-length counterexample: spectrum-factored objectives tie | [OrientedFinalRigidity.lean](../AssemblyP1/OrientedFinalRigidity.lean): **spectrum_objective_tie** | Kernel-checked; equal spectra give equal objective values for every spectrum-factored objective (cor:same-length-zero), **not** maximizer uniqueness |
| Variable-length primitive identifiability iff nonbranching | [ScalarPrimitiveSpellings.lean](../AssemblyP1/ScalarPrimitiveSpellings.lean): **identifiable_iff_nonbranching** | Kernel-checked; primitive truth, no external complete-spectrum uniqueness premise |
| Same-length complete-spectrum fibre count and singleton criterion | [FibreCountArithmetic.lean](../AssemblyP1/FibreCountArithmetic.lean): **fibre_mobius_inversion**, **fibre_totient** | Exact orbit formula, stabilizer weights, and singleton criterion kernel-checked in [SpectrumFibreBurnside.lean](../AssemblyP1/SpectrumFibreBurnside.lean) and [GenomeSpectrumFibre.lean](../AssemblyP1/GenomeSpectrumFibre.lean); the graph-factorial BEST evaluation, weighted arborescence sum and root independence are also kernel-checked in [SpectrumBEST.lean](../AssemblyP1/SpectrumBEST.lean) and [SpectrumBESTWeights.lean](../AssemblyP1/SpectrumBESTWeights.lean); the intermediate primitive-orbit Möbius interpretation and its divisor sum are kernel-checked in [PrimitiveFibreCount.lean](../AssemblyP1/PrimitiveFibreCount.lean) |
| Exact robust same-length oriented ML iff | [RobustSameLengthIff.lean](../AssemblyP1/RobustSameLengthIff.lean): **robust_iff_unique_spectrum** | Kernel-checked; paper states only the beatability direction (prop:beatability) |
| Source-faithful full-overlap molecule ML maximality iff | [FullOverlapMoleculeML.lean](../AssemblyP1/FullOverlapMoleculeML.lean): **robust_maximality_iff_unique** | Kernel-checked; paper states only negative molecule witnesses (thm:cex-molecule) |
| Whole-walk spelling preservation for the explicitly defined reduced graph | [Section62SpellingReductionCandidate.lean](../AssemblyP1/Section62SpellingReductionCandidate.lean): **transitivelyReducedSpelling**; [Section62GlobalSpellingPreservation.lean](../AssemblyP1/Section62GlobalSpellingPreservation.lean): **global_walk_signed_expansion** | Kernel-checked for equal-length oriented signed strands, with specified signed-incidence and graph hypotheses; does not justify arbitrary longer-overlap-only reductions |
| Same-length genuine §6.2 maximizer and rotation uniqueness | [SameLength62Maximizer.lean](../AssemblyP1/SameLength62Maximizer.lean): **informationFeasible_62_maximizer_of_exact_R**; [SameLength62Uniqueness.lean](../AssemblyP1/SameLength62Uniqueness.lean): **unique_62_maximizer_up_to_rotation** | Requires actual realized placements, **truth and competitor candidacy**, oriented reads and equal length |
| Exact multinomial witness AAABB → AAAAB | [FixedLengthExactCounterexample.lean](../AssemblyP1/FixedLengthExactCounterexample.lean): **fixed_length_exact_counterexample**, **likelihood_ratio** | Kernel-checked strict ratio 2, placement-based feasibility |
| Fixed-N binomial witness AAACC → AAAAC | [FixedLengthBinomialCounterexample.lean](../AssemblyP1/FixedLengthBinomialCounterexample.lean): **fixed_length_binomial_counterexample** | Kernel-checked ratio 1125/512, zero-count factors included |
| Same-length truth-candidacy boundary AABB → ABAB | [SameLengthExactMLCounterexample.lean](../AssemblyP1/SameLengthExactMLCounterexample.lean): **same_length_exact_ML_refutation_62**, **truth_likelihood**, **competitor_likelihood** | Truth is **not** §6.2-admissible; competitor is. Exact multinomial values 1/8 and 1/2 |
| Oriented variable-length boundary AAATT → AAAATT | [OrientedVariableLengthSe62.lean](../AssemblyP1/OrientedVariableLengthSe62.lean): **oriented_variable_length_se62_counterexample** | [Direct witness](../scripts/verify_oriented_variable_length_se62.py), [multiplicity amplification](../scripts/verify_oriented_variable_length_se62_amplification.py). The all-M family is also kernel-checked: [Headlines.lean](../AssemblyP1/Headlines.lean), **infinite_variable_length_failure** |
| Reverse-complement molecule variable-length counterexample | [Section62BridgingCounterexample.lean](../AssemblyP1/Section62BridgingCounterexample.lean): **se62_bridging_bidirected_flow_counterexample** | [Independent verifier](../scripts/verify_se62_bridging_flow_counterexample.py); molecule types differ from oriented types |
| Historical matched-string W1: AAATAT → AAAAAT | [HistoricalCoverageSameLengthWitnesses.lean](../AssemblyP1/HistoricalCoverageSameLengthWitnesses.lean): **W1.w1_historical_literal_se62_flow_counterexample** | [247c verifier](../scripts/verify_247c_historical_witnesses.py), full historical triple-repeat clause, genuine bidirected flows, exact/binomial ratios 3 and 5 |
| Historical matched-string W2: ATATACAC → ATACACAC | Same file: **W2.w2_historical_literal_se62_flow_counterexample** | Same script; truth and competitor per-occurrence feasible, ratios 3/2 and 9/5 |
| Historical matching differs from placements | [HistoricalCovers.lean](../AssemblyP1/HistoricalCovers.lean), [HistoricalCoverageSameLengthWitnesses.lean](../AssemblyP1/HistoricalCoverageSameLengthWitnesses.lean): **regA_historicalCovers**, **regB_not_historicalCovers** | [Historical predicate audit](../scripts/verify_historical_coverage_audit.py); coverage predicates differ. Full historical/placement incomparability now kernel-checked: [ResearchAnswers.lean](../AssemblyP1/ResearchAnswers.lean) **historical_and_placement_incomparable** |
| Finite sampling witness AABBC → AABC | [FiniteSamplingCounterexample.lean](../AssemblyP1/FiniteSamplingCounterexample.lean): **finite_sampling_counterexample**, **likelihood_ratio** | **Kernel-checked**, ratio 25/16; not merely an exact computation |
| Non-spellable §6.2 flow optimum | [Section62NonSpelledFlow.lean](../AssemblyP1/Section62NonSpelledFlow.lean): **nonspelled_se62_flow_domain_countermodel** | [Flow script](../scripts/verify_se62_nonspelled_flow_domain.py); a feasible optimum need not be a genome |
| Disconnected full-overlap optimum | [Section62FullOverlapDisconnected.lean](../AssemblyP1/Section62FullOverlapDisconnected.lean): **full_overlap_disconnected_optimum** | [Flow script](../scripts/verify_se62_full_overlap_disconnected_optimum.py); disconnected does **not** imply non-spellable |
| Graver-basis criterion for integral-flow rigidity | [GraverRigidity.lean](../AssemblyP1/GraverRigidity.lean): **GraverBasis.rigid_iff_forall_graver_not_inbox** | [GraverRigidityAudit.lean](../AssemblyP1/GraverRigidityAudit.lean), for the specified finite positive circulation domain |
| Unconstrained-KKT counterexample at a discrete exact-multinomial optimum | [SeparableConvexKKTRefutation263.lean](../AssemblyP1/SeparableConvexKKTRefutation263.lean): **mlCost_slope_neg**, **mlCost_slope_ne_zero**, **mlCost_slope_at_truth**, **truth_gradient_ne_zero** | [Axiom audit](../AssemblyP1/SeparableConvexKKTRefutation263Audit.lean). In the four-class `AAABBB` case all positive truth-count slopes are `-1`, not zero; this refutes *unconstrained* stationarity, while the constrained fixed-total multiplier remains valid. Does not settle arbitrary RC §6.2 flow optimization. |
| Fixed-N binomial effective-weight criterion | [FixedNBinomialEffectiveWeights.lean](../AssemblyP1/FixedNBinomialEffectiveWeights.lean): **effectiveProduct_eq_binomialNumerator**, **every_observation_effectiveProduct_le_iff** | [Effective-weights script](../scripts/verify_fixedn_effective_weights_259.py). This is a surrogate objective, not exact iid ML |
| Gibbs/KL maximality and equality of read laws | [PopulationGibbs.lean](../AssemblyP1/PopulationGibbs.lean): **truth_is_population_maximizer**; [PopulationMaximizerUnrestricted.lean](../AssemblyP1/PopulationMaximizerUnrestricted.lean): **population_maximizer_unrestricted** | Maximality alone does **not** establish uniqueness |
| **Unconditional primitive-P2 population uniqueness** | **[Issue94Complete.lean](../AssemblyP1/Issue94Complete.lean): population_unique_ML** | Fully qualified: **AssemblyP1.Issue94Complete.population_unique_ML**. **No EulerianCycleObstruction hypothesis**. Internally proved long-window step; see its **#print axioms** |
| Primitive-P2 intrinsic length bound and class finiteness | [PrimitiveP2FiniteClass.lean](../AssemblyP1/PrimitiveP2FiniteClass.lean): **primitive_P2_len_le**, **primitiveP2Class_finite** | [PrimitiveP2FiniteClassAudit.lean](../AssemblyP1/PrimitiveP2FiniteClassAudit.lean); bound 2q^(L−1), no arbitrary genome-length cutoff |
| Tightness of the length bound at K = 1 | [PrimitiveP2FiniteClassTight.lean](../AssemblyP1/PrimitiveP2FiniteClassTight.lean): **exists_primitive_P2_at_bound_K1**, **maxLen_two**, **no_triple**, **repeat_consec**, **not_interleaved** | [PrimitiveP2FiniteClassTightAudit.lean](../AssemblyP1/PrimitiveP2FiniteClassTightAudit.lean); the doubled-alphabet word `0 0 1 1 … (q−1)(q−1)` attains `G = 2q = maxLen 2` for **every** `q ≥ 2`, using the source-faithful maximal-repeat definitions |
| Finite-family Hellinger union bound | [FiniteReadRecovery.lean](../AssemblyP1/FiniteReadRecovery.lean): **eventProb_pairwise**, **eventProb_wrong_le_sum**, **eventProb_wrong_tendsto_zero** | [FiniteReadRecoveryAudit.lean](../AssemblyP1/FiniteReadRecoveryAudit.lean); iid read laws, finite distinguishable family |
| Explicit finite-family sample-size threshold | [Headlines.lean](../AssemblyP1/Headlines.lean): **finite_family_uniform_error_bound**, **finite_family_sample_size**, **primitive_p2_finite_family_recovery** | Kernel-checked with actual DNA reads, including zero affinity; one read suffices in that case. |
| Complete primitive-P2 finite-read confidence | [PrimitiveP2FiniteClass.lean](../AssemblyP1/PrimitiveP2FiniteClass.lean): **all_primitiveP2_ML_confidence** | [FiniteReadRecoveryP2Complete.lean](../AssemblyP1/FiniteReadRecoveryP2Complete.lean): **finite_primitiveP2_ML_confidence**; no finite-family input for the **entire** class |
| Explicit uniform exponential exact-ML error rate | [PrimitiveP2UniformSeparation.lean](../AssemblyP1/PrimitiveP2UniformSeparation.lean): **readLaw_separation**, **one_sub_hellinger_ge_of_gap**, **primitiveP2_exponential_error_bound**, **primitiveP2_ML_confidence_explicit**, **readLawFamily_card_le** | [PrimitiveP2UniformSeparationAudit.lean](../AssemblyP1/PrimitiveP2UniformSeparationAudit.lean); bound `N_C exp(-n/(8 B^4))`, `B = 2 q^(L-1)`, threshold `n >= 8 B^4 log(N_C/delta)`. Constants deliberately loose (exponential in `L`); exact oriented iid only; not universal ML and not the MB09 product-binomial surrogate |
| Unrestricted length nonidentifiability | [Headlines.lean](../AssemblyP1/Headlines.lean): **doubled_length_nonidentifiability** | **Kernel-checked**: every truth and its doubled genome have identical read laws and distinct lengths, so unique unrestricted genome recovery cannot hold in general. In contrast, paper Propositions prop:p2-linear-rate and prop:p2-linear-sharpness now prove matching Theta(1/B) separation over primitive-P2 oriented candidates, with the best constant still open. |
| Bridging-conditioned ML error bound | [ConditionalBridgingError.lean](../AssemblyP1/ConditionalBridgingError.lean): **conditional_wrong_le_affinity_sum** | **Kernel-checked** for any positive-probability conditioning event; see the decision-bounds appendix. |
| Per-truth finite-sample ML non-monotonicity | [NonmonotonicityWitness281.lean](../AssemblyP1/NonmonotonicityWitness281.lean): **succ_one**, **succ_two**, **success_not_monotone** | [Exact enumeration script](../scripts/verify_nonmonotonicity_witness_281.py). The n=1,2 result is kernel-checked; later tabulated values are independently computed |
| Strong consistency on a finite identifiable family (eventual a.s. exact-ML selection; P(correct at n) -> 1; no finite n supplied) | [Strong consistency proposition](../paper/sections/i-population-and-identifiability.tex): **prop:strong-consistency** (Section **sec:strong-consistency**) | **Kernel-checked:** [CountableMAPConsistency.lean](../AssemblyP1/CountableMAPConsistency.lean), `ae_finite_ML_consistent` and `finite_ML_error_tendsto_zero`, via Hellinger bounds and Borel–Cantelli on the actual infinite iid stream. Exact mechanism check: [verify_strong_consistency_265.py](../scripts/verify_strong_consistency_265.py) |
| One-sided likelihood-ratio exponent for finite identifiable families: E_+(p,q)=-ln inf_{t>0} E_p[(q/p)^t], with errors counted on L_q >= L_p, and asymptotic family rate E_* = min_D E_+ | [Decision-bounds appendix](../paper/sections/e-decision-bounds.tex): **prop:chernoff-refinement**, **rem:chernoff-sharp** | **Kernel-checked in exponential-base form** ([OneSidedRateLimit.lean](../AssemblyP1/OneSidedRateLimit.lean)): the symmetric Chernoff information with t in [0,1] is not always sharp for this one-sided event. The AAB/AABB genome example (L=2) has zero error at all positive sample sizes, E_+=infinity, but symmetric Chernoff ln(4/3). The Hellinger rho_* result remains kernel-checked in [FiniteReadRecovery.lean](../AssemblyP1/FiniteReadRecovery.lean). [Revised note](../archive/research/notes/chernoff-exponent-finite-recovery-265.md); [independent verifier](../scripts/verify_chernoff_finite_recovery_265.py) |
| Exact strict ML failure for clean unit-count genomes and two-sided bounds | [ExactMLSupportUnion.lean](../AssemblyP1/ExactMLSupportUnion.lean): **all_in_union_probability**, **clean_known_length_exact**, **clean_known_length_bounds**; [Headlines.lean](../AssemblyP1/Headlines.lean): **clean_unit_spectrum_exact_error** | Kernel-checked: full same-length nonrotation family, finite-n inclusion-exclusion; the exact all-positive-sample-size ACGT formula is kernel-checked in [CleanACGTExactRisk517.lean](../AssemblyP1/CleanACGTExactRisk517.lean), **exact_failure**. |
| Exact tilted finite-sample likelihood-ratio identity | [ExactMLTiltFormula.lean](../AssemblyP1/ExactMLTiltFormula.lean): **pair_error_tilt_exact**, **noisy_pair_error_tilt_exact** | Kernel-checked for arbitrary finite laws with positive common-support moment, including the actual substitution model and rate zero. Does not by itself prove a local-limit prefactor. |
| Exact nonmonotonicity in the clean known-length model | [CleanAAAACExactRisk517.lean](../AssemblyP1/CleanAAAACExactRisk517.lean): **identifiable**, **exact_failure_two**, **exact_failure_three**, **nonmonotone** | Kernel-checked: truth AAAAC, L=2, exact all-competitor failure 13/25 and 71/125. |
| Exact nonmonotonicity in the noisy known-length model | [NoisyACExactRisk517.lean](../AssemblyP1/NoisyACExactRisk517.lean): **identifiable**, **error_one**, **error_two**, **nonmonotone** | Kernel-checked: truth AC, L=2, epsilon=1/10; all wrong same-length spellings, exact failure 17/90 and 2771/8100. |
| Sharp fixed-truth polynomial prefactor for strict ML failure | [Proposition in decision-bounds appendix](../paper/sections/e-decision-bounds.tex): **prop:sharp-prefactor** | Paper proof using Berry–Esseen. Kernel-checked pieces: [ExactMLPrefactorTransfer.lean](../AssemblyP1/ExactMLPrefactorTransfer.lean), **lower_from_interval**, **upper_from_intervals**; [ExactMLBoundaryTilt.lean](../AssemblyP1/ExactMLBoundaryTilt.lean), **positive_drift_boundary_bounds**; [ExactMLInteriorTilt.lean](../AssemblyP1/ExactMLInteriorTilt.lean), **full_support_interior**. Full-support square-root upper bound is kernel-checked in [ExactMLSharpUpper.lean](../AssemblyP1/ExactMLSharpUpper.lean), **full_support_pair_upper**, **full_support_family_upper**, **noisy_failure_sharp_upper**, via [ExactMLIntervalUpper.lean](../AssemblyP1/ExactMLIntervalUpper.lean). Matching full-support lower bound and actual noisy genome sharp order kernel-checked in [ExactMLSharpLower.lean](../AssemblyP1/ExactMLSharpLower.lean), **noisy_failure_sharp_order**, **full_support_family_order**, **interior_pair_lower**, using [ExactMLIntervalLower.lean](../AssemblyP1/ExactMLIntervalLower.lean). The full support-sensitive classification is kernel-checked in [ExactMLSharpSupport.lean](../AssemblyP1/ExactMLSharpSupport.lean), **negative_drift_pair_order**, [ExactMLBoundaryLimit.lean](../AssemblyP1/ExactMLBoundaryLimit.lean), **zero_drift_limit**, **positive_drift_limit**, and [ExactMLFamilySharp.lean](../AssemblyP1/ExactMLFamilySharp.lean), **family_zero**, **family_boundary_order**, **family_interior_order**, **noisy_failure_classification** (all noise rates including zero and one), **clean_failure_eq** (equality with the original clean probability). The ordinary CLT is used only for the zero-drift limit; the sharp interior estimates do not require Berry–Esseen. |
| Exact finite-n minimax/optimal recovery for one explicit read family (`A=(1/2,1/2)`, `B=(3/4,1/4)`, `C=(1/4,3/4)`): prior-averaged `n*=85` and minimax-over-truths `n*=87` for 99%; least-favourable prior + optimally tie-split certificate; kernel-checked Hellinger union bound is conservative (`n=153`) | [Decision-bounds appendix](../paper/sections/e-decision-bounds.tex): **rem:minimax-sample-size** | **Paper-level, classical (EXTERNAL)**: finite Bayes risk, minimax = maximum Bayes risk over priors, Berger 1985; Lehmann & Casella 1998; NOT kernel-checked. Abstract Bayes optimality is kernel-checked ([FiniteBayesDecision.lean](../AssemblyP1/FiniteBayesDecision.lean), [FiniteMapOptimality.lean](../AssemblyP1/FiniteMapOptimality.lean)). Note [minimax-finite-recovery-265.md](../archive/research/notes/minimax-finite-recovery-265.md); exact check [verify_minimax_finite_recovery_265.py](../scripts/verify_minimax_finite_recovery_265.py) |
| Spelling preservation and unsafe overlap deletion | [Section62GlobalSpellingPreservation.lean](../AssemblyP1/Section62GlobalSpellingPreservation.lean): **global_walk_signed_expansion**; [Section62ReductionMismatch.lean](../AssemblyP1/Section62ReductionMismatch.lean): **longer_is_not_spelling_preserving** | Distinguishes graph connectivity from correctly spelled genome sequences |

The AAABCBC → AAAAABC ratio 27 is an independently verified finite
computation, **not** claimed as a Lean theorem here:
[verify_readtiled_exact_counterexample.py](../scripts/verify_readtiled_exact_counterexample.py).

## Population theorem: do not confuse these two endpoints

[PopulationUniqueness.lean](../AssemblyP1/PopulationUniqueness.lean)
contains **population_unique_ML_up_to_rotation**, but its declaration has
an explicit hypothesis **hPevzner : EulerianCycleObstruction**.
It is a useful conditional interface, **not the proof** of the unconditional
result asserted in the paper.

The correct published-paper endpoint is
**AssemblyP1.Issue94Complete.population_unique_ML** in
[Issue94Complete.lean](../AssemblyP1/Issue94Complete.lean).
It assumes a positive genome length, read length at least two,
primitivity and P2 of the truth. It concludes (i) population
maximality and (ii) rotation uniqueness of every population tie against
all positive-length P2-admissible candidates. It has no separate
Eulerian-obstruction input; its long-window obligation is discharged
internally. The two propositions are **not interchangeable**.

## Evidence and modeling boundaries

- **External reconstruction:** The original Not-So-Greedy and historical
  matched-string predicates come from Shomorony et al. (2016).
  The conditional-Bayes derivation assumes their reconstruction guarantee
  through a decoder-correctness interface.
- **Model distinction:** Placement-based feasibility, historical
  matched-string bridging, oriented reads, and reverse-complement molecule
  types represent different experiments and cannot be swapped silently.
- **Scripts versus proofs:** A script establishes only its finite
  arithmetic or enumerative scope. An axiom audit applies to the *exact*
  named theorem, not every theorem in a similarly named module.
- **Error-exponent caveat:** Primitive-P2 finiteness ensures a strict
  exponential rate, and `PrimitiveP2UniformSeparation` now supplies an explicit
  one (`N_C exp(-n/(8 B^4))`, `B = 2 q^(L-1)`). The constants are deliberately
  loose --- `B` is exponential in the read length `L` and `N_C` is enormous ---
  so this is a positive rate, not a practical sample-depth estimate. The bound
  is on the probability of exact-ML error, not on the likelihood, and it does
  not make per-truth finite-sample success monotone.
  The sharper 1/(64B) theorem is now kernel-checked; the matching de Bruijn
  family is kernel-checked in DeBruijnSharpness.lean, establishing Theta(1/B) worst-case separation.
  The best constant remains open.
- **Historical filenames:** Some files retain issue-numbered names for
  repository traceability. The paper instead uses theorem names and this
  index preserves the exact paths needed to reproduce them.


## Oriented AAATT historical witness and unrestricted finite-sample bound

The revised paper's introductory example and
\`thm:aaatt-unrestricted\` use the exact oriented, uniform-start
read law. On \`S=AAATT\` at \`L=3\` all five truth read types
appear in the example; the historical matched-string coverage and
triple-bridging conditions are proved directly in the paper.
The exact likelihood ratio against \`D=AAAATT\` is
\`15625/11664\`.

The complete finite-sample statement is **kernel-checked** in
[AAATTCountBound.lean](../AssemblyP1/AAATTCountBound.lean):
`truth_primitive`, `strict_competitor_of_count_ne`,
`aaatt_binomial_bound`, `aaatt_rate`, `aaatt_success_tendsto_zero`,
and `complete_and_historical_success_tendsto_one`.
The formal necessity argument uses a rational balanced tangent and the
iid Bernoulli pushforward rather than the printed explicit family
`D(j,k)=A^(j+2)TT(AATT)^(k-1)`. Its exact finite construction and
historical coverage calculations are independently checked by
`scripts/verify_aaatt_historical_kkt.py` in CI.
The full multivariate branching theorem below is separate.


## Fixed-truth unrestricted ML obstruction on branching read-support graphs

\`thm:unrestricted-branching-rate\` is **kernel-checked** in [UnrestrictedBranchingRate.lean](../AssemblyP1/UnrestrictedBranchingRate.lean).
It uses the integer circulation realization lemma (positive rational
balanced de Bruijn flows on the truth support are realized by genuine
circular spellings), first-order stationarity of the exact
log-likelihood, and an elementary multivariate lattice
anti-concentration bound. The manuscript uses Fourier inversion; the independent Lean proof uses a discrete masked-fair-coin argument.
For fixed truth and read length, if the support graph has
\`d = |E|-|V| > 0\`, then
\`P(truth is unrestricted exact-ML maximizer)=O(n^(-d/2))\`.

The theorem does not imply a
uniform bound when genome length or read length varies with sample
size. It does not extend to the primitive-P2-restricted maximum
likelihood candidate class or non-spellable physical flow
optimizers. This is the rigorous fixed-truth version of the
reviewer's stationarity/codimension proposal, not a resolution
of the growing-genome threshold question.


## paper-v1.2.0: Unattained ML, one-sided length bounds, MAP priors

Theorem \`thm:unattained-ML\` is now **kernel-checked** (see the explicit endpoint below). For primitive P2 truth \`AAACAC\` at \`L=3\` and a
seven-read sample with an extra \`AAC\`, an irrational law
with coefficients in \`Q(sqrt(73))\` uniquely maximizes the
likelihood on the **complete four-letter de Bruijn flow
polytope**. Every finite circular genome has a rational
read law, but positive rational Eulerian circulations
converge to that unique optimum, so the maximum is not
attained. \`scripts/verify_irrational_ml_nonattainment.py\`
certifies exact KKT equalities on the five observed edges,
strict dual inequalities on all 59 unobserved edges,
rational balance, and explicit circular Eulerian
approximations. This independent test complements, rather than replaces, the Lean proof.

Theorem \`thm:one-sided-length-window\` derives from
the primitive-P2 gcd-one theorem and complete-spectrum
uniqueness. If the truth has length G, no non-rotation
genome of length less than 2G can have the same oriented
read law, even without competitor P2 or primitivity.
The finite-family Hellinger bound gives exponential exact-ML recovery over any
supplied length ceiling B with G <= B < 2G. The identifiability theorem, doubled-genome witness, and finite-family bound are kernel-checked in [OneSidedP2LengthWindow.lean](../AssemblyP1/OneSidedP2LengthWindow.lean). The exact full rotation-class candidate space, ML existence, explicit error bound with |C_B|-1 competitors, and almost-sure eventual uniqueness are kernel-checked in [BoundedLengthOrbitML.lean](../AssemblyP1/BoundedLengthOrbitML.lean).
\`scripts/verify_one_sided_length_window.py\` exhaustively
compares AAATT and AAACAC against 40,956 candidate
binary circular genomes of lengths through 2G+2.
The double-length boundary is sharp because S squared
is a read-law twin.

**Lean geometric-prior MAP:** [LengthPriorMAP.lean](../AssemblyP1/LengthPriorMAP.lean) proves prior summability on genuine rotation classes and MAP attainment for every positive-marginal sample. [IidStreamMeasure.lean](../AssemblyP1/IidStreamMeasure.lean) constructs the actual infinite iid categorical stream and verifies its finite-prefix probabilities. [CountableMAPConsistency.lean](../AssemblyP1/CountableMAPConsistency.lean) proves **ae_eventual_unique_MAP** for any countable class with summable weights and lower-weight observational twins, via first-hit events and the weighted Hellinger bound. [GeometricMAPConsistency.lean](../AssemblyP1/GeometricMAPConsistency.lean) proves **fixed_truth_eventual_MAP** and **fixed_truth_eventual_posterior_MAP** over all lengths and all rotation classes, using the one-sided P2 theorem for the truth alone; distinct law-equivalent classes must have at least twice its length. All these endpoints correspond to Proposition `prop:length-prior-map`. The proof is for the actual iid law of each fixed truth, not only a prior-averaged mixture.

The remaining unformalized parts are not claimed as kernel-checked Lean theorems. In particular, the
fixed-genome and bounded-length rates are not uniform
over a growing-genome bridging threshold.


## Balanced-flow supremum and exact attainability

\`thm:flow-supremum-attainment\` gives a kernel-checked
characterization of unrestricted exact multinomial likelihood.
The supremum over all finite circular genomes equals the
attained maximum of the concave log-likelihood over the compact
polytope of nonnegative unit-mass balanced read circulations.
A maximizing \`genome\` exists if and only if at least one
optimal flow has rational masses and connected positive-edge
support. Connected rational flows are realized by Eulerian
spelling; positive uniform perturbations of rational cycle
decompositions make realizable genome laws dense in the
balanced polytope.

\`prop:balanced-sample-attainment\` is a more operational
special case, now **kernel-checked** in [BalancedSampleAttainment.lean](../AssemblyP1/BalancedSampleAttainment.lean): for a balanced observed count vector, the
unique optimal real law is exactly the empirical read
distribution. The unrestricted maximum is attained
iff the observed support graph is connected. Even rational
optimizers can fail to correspond to any one circular genome:
a sample consisting of \`AAA, CCC\` at read length three has
supremum \`1/4\` for ordered reads, approached by
\`A^m C^m\`, but no maximizing genome.

\`scripts/verify_unrestricted_flow_attainment.py\` checks
every binary read-count vector with entries 0--2 for the
eight 3-mers, enumerates connected and disconnected balanced
flows, spells all 114 connected cases, verifies finite
non-attainment for the disconnected two-loop witness,
and constructs connected, full-support rational
approximants. The general theorem is proved in [RationalBalancedDensity.lean](../AssemblyP1/RationalBalancedDensity.lean) (**real_balanced_eq_closure**) and [UnrestrictedFlowSupremum.lean](../AssemblyP1/UnrestrictedFlowSupremum.lean) (**flowLogScore_eq_counts**, **unrestricted_log_supremum**, **unrestricted_multinomial_log_supremum**, **multinomial_max_exists_iff_rational_connected**). The density proof uses integer path-divergence correction rather than assuming cycle decomposition. The balanced-sample criterion is proved by
**empirical_product_optimal**, **empirical_product_tie_iff**,
**balanced_max_iff_empirical**, and
**balanced_multinomial_attainment_iff_connected**.

## Verifying an exact paper revision

The PDF title page displays the source revision date. Appendix C, under
“Source files and proof checks,” gives the full Git commit URL, edition,
Lean toolchain version, and Mathlib commit. Appendix B links each formal
claim to its declaration at that commit.

The [Documents workflow](../.github/workflows/documents.yml) generates
`paper/lean-proof-links.tex` from the manuscript and Git revision. It
rebuilds the PDF from the standalone LaTeX ZIP and compares the resulting
bytes with the repository build. The [PDF checker](../paper/verify-proof-links.py)
checks the visible metadata and the actual hyperlink annotations in the PDF.
The [Lean CI workflow](../.github/workflows/ci.yml) separately checks each
linked declaration's defining module and line against Lean's source metadata.

The [paper build guide](../paper/README.md#arxiv-submission) describes how
to reproduce a downloadable PDF and verify its checksum with the JSON
build record. For the exact version of this proof index that accompanies
a downloaded manuscript, open `docs/verification.md` at the commit shown
in the PDF or the build record.


## Irrational optimum and non-attainment

[IrrationalOptimizerWitness.lean](../AssemblyP1/IrrationalOptimizerWitness.lean)
proves **irrational_nonattainment** for the precise AAACAC sample in the
paper, including the primitive generating genome, realized sample,
positive likelihood, unique explicit irrational balanced optimizer,
finite supremum and nonexistence of a finite circular ML genome.
**star_unique** checks the optimizer over the entire four-letter overlap
graph via [StrictFlowCertificate.lean](../AssemblyP1/StrictFlowCertificate.lean).
The P2 property is kernel-checked in [IrrationalWitnessP2.lean](../AssemblyP1/IrrationalWitnessP2.lean) by **truth_p2**.

## Exact finite-sample unrestricted maximality via rational potentials

\`thm:unrestricted-kkt-certificate\` is an exact
**kernel-checked**, necessary-and-sufficient condition
for whether a specified circular genome S maximizes
the oriented exact multinomial likelihood against
genomes of **arbitrary length**, for a fixed finite
read sample x.

If any observed read has zero probability under S,
S cannot maximize likelihood. Otherwise let
p_e=c_S(e)/|S| and n=sum(x). Then S is an unrestricted
maximizer if and only if rational vertex potentials
h_v solve

- h_head(e) - h_tail(e) = n - x_e/p_e, for p_e>0;
- h_head(e) - h_tail(e) <= n, for p_e=0.

These conditions are the KKT equations for the
balanced-read-flow polytope and follow from density
of finite-genome distributions. Since p is rational,
they reduce to rational difference constraints:
each equality is represented by two inequalities;
Bellman--Ford finds rational potentials or a
negative-cycle obstruction. Runtime is polynomial
in the explicitly represented q^L de Bruijn graph
(therefore exponential in the read length in general).
This decides **maximality of a given candidate**, not
discovery of the unknown genome.

\`scripts/verify_unrestricted_KKT_potentials.py\`
uses only the Python standard library and exact
\`fractions.Fraction\` arithmetic. It verifies the
AAATT failure, the irrational AAACAC failure,
positive and negative boundary samples, and
independently checks 732 small truth/sample pairs,
including 76 valid certificates, against direct
likelihood comparisons over all distinct binary
circular read laws to length eight.
The mathematical equivalence is kernel-checked in [UnrestrictedPotentialCertificate.lean](../AssemblyP1/UnrestrictedPotentialCertificate.lean), **exact_multinomial_max_iff_potential**. The Bellman–Ford operation bound remains a paper argument.


## Uniform linear primitive-P2 Hellinger separation (#423)

Paper Proposition prop:p2-linear-rate improves the uniform
primitive-P2 **oriented** finite-iid Hellinger separation
from the existing Lean-checked 1/(8 B^4) to the kernel-checked 1/(64 B). The resulting exact ML error bound is
N_C * exp(-n/(64B)). The proof uses the already Lean-checked
P2 (L-1)-mer multiplicity cap, the L>G case handled by
primitivity, and a finite angular gap among the three
positive multiplicity ratios {1/2, 1, 2}.

**Proof status:** [PrimitiveP2LinearSeparation.lean](../AssemblyP1/PrimitiveP2LinearSeparation.lean) kernel-checks **primitiveP2_linear_gap**, **linear_error_bound**, and **linear_confidence_bound**, using the determinant proof in [SmallCountHellinger.lean](../AssemblyP1/SmallCountHellinger.lean). Its optimal constant remains open; the kernel-checked matching de Bruijn
upper family ([DeBruijnSharpness.lean](../AssemblyP1/DeBruijnSharpness.lean), Proposition prop:p2-linear-sharpness) shows
that the exponent 1 is sharp even for fixed alphabet size.
See [proof and scope](../archive/research/notes/primitive-p2-linear-rate.md) and
[independent small-profile regression](../scripts/verify_p2_linear_rate.py).

## Primitive-P2 strand-collapsed molecule-class ambiguity (GitHub #422)

The kernel-checked Proposition
[rc-p2-ambiguity](../paper/sections/i-population-and-identifiability.tex) proves that
for each read length L>=2 the two primitive, maximal-repeat-P2
circles A^L C T^(L-1) and A^L G T^(L-1) are not dihedrally
equivalent but have the same length-L reverse-complement-class
law. See [precise model and general proof](../archive/research/notes/rc-p2-molecule-ambiguity.md),
[physical-RC likelihood source audit](../archive/research/notes/physical-rc-likelihood-source-audit-422.md),
and [exact small-size regression](../scripts/verify_rc_p2_ambiguity.py)
for L=2..12. [StrandCollapsedIdentifiability.lean](../AssemblyP1/StrandCollapsedIdentifiability.lean)
proves the general construction for every L>=2, with primitive P2,
non-dihedral equivalence, and equality of normalized molecule read laws.
The public endpoint is
[Headlines.lean](../AssemblyP1/Headlines.lean),
`primitive_p2_strand_collapsed_nonidentifiability`.
It does not assert correspondence with the historical
bidirected MB09 molecule likelihood; that source bridge is open. No
oriented=physical equivalence is assumed.

## Manuscript-wide interpretation checks

- **Unrestricted exact-ML inconsistency:** Theorem `thm:unrestricted-branching-rate` is kernel-checked for every fixed oriented truth whose complete read-support graph branches. Its probability of being an unrestricted maximizer is `O(n^(-d/2))` with `d=|E|-|V|>0`; the finite-read failure is not just an isolated witness. The full flow-polytope account explains the overfitting mechanism. Both the qualitative zero limit and the polynomial rate are independently Lean-formalized (see below). Neither is a claim uniform over growing genomes.
- **Historical matching to oriented rigidity:** Proposition `prop:historical-feasible-support` and Corollary `cor:historical-oriented-same-length` are end-to-end Lean-checked. [HistoricalFeasibilityIngredients.lean](../AssemblyP1/HistoricalFeasibilityIngredients.lean) establishes the vertex multiplicity cap and omitted maximal-repeat excursion contradiction. [HistoricalWindowExcursion.lean](../AssemblyP1/HistoricalWindowExcursion.lean) proves the backward maximal repeat extension and gap separation; [HistoricalSupportFeasibility.lean](../AssemblyP1/HistoricalSupportFeasibility.lean) proves the support proposition without constructing a contracted graph. [HistoricalObservedOnlyUniqueness.lean](../AssemblyP1/HistoricalObservedOnlyUniqueness.lean) transfers the literal bridging predicate to P2 and proves the full observed-only corollary including periodic truths. The auxiliary [NoncrossingExcursion.lean](../AssemblyP1/NoncrossingExcursion.lean) independently formalizes the interval argument used in the manuscript. Neither the false placement implication nor a physical bidirected transfer is claimed.
- **One-sided length-window error rate:** Corollary `cor:length-window-ML` has the explicit kernel-checked bound `(|C_B|-1) exp(-n/(8G^2 B^2))` for `G<=B<2G`, truth primitive P2, and *unrestricted* competitors of lengths at most `B`. The derivation uses the nonzero integer coordinate difference and Hellinger affinity. The finite-family bound is kernel-checked in [OneSidedP2LengthWindow.lean](../AssemblyP1/OneSidedP2LengthWindow.lean), and the exact rotation-class bound in [BoundedLengthOrbitML.lean](../AssemblyP1/BoundedLengthOrbitML.lean).
- **Molecule example and sample-size comparators:** The Appendix F.1 variable-length molecule example has exact candidate-length multinomial ratio `125/108` as well as fixed-reference binomial ratio `9/8`. Both are independently verified by `scripts/verify_247c_historical_witnesses.py`. Appendix E correctly compares the conservative worst-case per-truth size `153` to the minimax threshold `87` (ratio `153/87`), while `85` is the different *prior-averaged* Bayes threshold.

## Post-v1.6.5 claim-precision audit

- **Unrestricted ML overclaim removed:** historical matched-string coverage does not imply full observed read support. Same-length failures include historical molecule observations and, in the December revision, oriented candidates that introduce unobserved read types. The oriented corollary excludes reversals in every nonempty observed-only full-overlap class: historical bridging forces complete support when that class is feasible.
- **Branching-rate proof:** Theorem `thm:unrestricted-branching-rate` has a kernel-checked upper rate and matching lower rate for every fixed branching truth along sample sizes `n=Gt`, `t>=2`. [BranchingPotentialBox.lean](../AssemblyP1/BranchingPotentialBox.lean) constructs distinct central count profiles via rooted integer vertex potentials satisfying all KKT constraints. [CountTupleFibre.lean](../AssemblyP1/CountTupleFibre.lean) proves exact multinomial count-event probabilities, and [MultinomialLocalLower.lean](../AssemblyP1/MultinomialLocalLower.lean) gives a uniform local Stirling lower bound. The exponent is `d/2`, `d=|E|-|V|`. The separate [AAATTSharpness.lean](../AssemblyP1/AAATTSharpness.lean) proves the one-direction example. [BranchingArithmetic.lean](../AssemblyP1/BranchingArithmetic.lean) proves exact eventual arithmetic admissibility: the stationary signed totals form an integer subgroup with positive generator dividing the genome length; success is impossible off its multiples and eventually possible on them. Independent successful concatenation gives supermultiplicativity, which transfers the sharp rate to every sufficiently large admissible sample size. Leading constants and finite-size exceptions remain open.
- **Primitive-P2 read budget:** the kernel-checked separation `1-rho >= 1/(64B)` yields an ML error bound `N_C exp(-n/(64B))`, with `N_C < q^(B+1)`. Thus `n >= 64 B ((B+1) log q + log(1/delta))` is a sufficient worst-case bound, quadratic in `B` for fixed alphabet size. The earlier enumerated improvement factors (274, 903, 2116, 16648) compare against the weaker **quartic** separation bound, not against the linear one.
- **Proof-status table:** the full same-spectrum orbit count, weighted BEST enumeration, and singleton criterion are Lean-checked; the intermediate primitive-orbit Möbius interpretation for arbitrary divisor levels is also Lean-checked. The variable-length primitive nonbranching criterion is kernel-checked and appears explicitly in the ledger. The gcd-one case and equivalence of primitivity with a trivial rotation stabilizer are also Lean-checked. The unified theorem is now presented in the final synthesis, after the individual results.
- **Length-prior MAP:** the first-hit probability bound and two applications of Borel–Cantelli give almost-sure consistency directly under each fixed primitive-P2 truth law. Summability of the geometric rotation-class prior and strict preference within the observational-equivalence fibre are separately kernel-checked.
- **Sources:** Myers (1995) uses a Kolmogorov--Smirnov scoring objective and Nagarajan--Pop (2009) studies computational complexity; neither is identified with this manuscript's exact uniform-start circular read-count likelihood.

### Unrestricted likelihood: Lean verification (December 2026)

[UnrestrictedLikelihoodStationarity.lean](../AssemblyP1/UnrestrictedLikelihoodStationarity.lean) kernel-checks the relative-score sufficiency inequality, rational-direction stationarity, the sufficient balanced-potential certificate, and denominator clearing preserving normalization, support and balance. [UnrestrictedRationalRealization.lean](../AssemblyP1/UnrestrictedRationalRealization.lean) proves the realization of rational laws by circular words and the necessary directional score equation for a maximum over actual circular genomes, assuming the small rational perturbations preserve feasibility. The rational tangent-neighborhood argument is now discharged for every mass-zero, divergence-zero rational direction vanishing off the support. [NonbranchingSupportCycle.lean](../AssemblyP1/NonbranchingSupportCycle.lean) constructs the directed cycle and its uniform law from nonbranching and strong connectivity, without primitivity. [FiniteCategoricalHoeffding.lean](../AssemblyP1/FiniteCategoricalHoeffding.lean) specializes Mathlib Hoeffding to the finite tuple probability model. [UnrestrictedNonbranchingML.lean](../AssemblyP1/UnrestrictedNonbranchingML.lean), **unrestricted_nonbranching_success**, kernel-checks the full nonbranching lower bound on truth maximality, over all circular competitors. [CirculationTangentDimension.lean](../AssemblyP1/CirculationTangentDimension.lean) proves the rational tangent-space dimension lower bound. [FiniteIidAntiConcentration.lean](../AssemblyP1/FiniteIidAntiConcentration.lean) proves that the largest atom of a sum of iid nonconstant finite-support scores tends to zero. [UnrestrictedBranchingLimit.lean](../AssemblyP1/UnrestrictedBranchingLimit.lean), **unrestricted_ML_dichotomy**, proves the complete qualitative dichotomy, including the equivalence of branching and positive edge excess. All these endpoints are kernel-checked with only the standard permitted axioms. The full multivariate polynomial upper rate is now also kernel-checked by **unrestricted_branching_rate**. The independent proof uses [FairCoinAtomBound.lean](../AssemblyP1/FairCoinAtomBound.lean), [FiniteProductMass.lean](../AssemblyP1/FiniteProductMass.lean), [BernoulliInverseCount.lean](../AssemblyP1/BernoulliInverseCount.lean), [PairMaskLaw.lean](../AssemblyP1/PairMaskLaw.lean), [IndependentScoreAntiConcentration.lean](../AssemblyP1/IndependentScoreAntiConcentration.lean), [VectorAtomRate.lean](../AssemblyP1/VectorAtomRate.lean) and [TangentScoreDirections.lean](../AssemblyP1/TangentScoreDirections.lean). It partitions the iid sample into one independent block per score direction, conditions on pair-selection masks and applies an elementary central-binomial bound with an inverse-count expectation. The rate constant may depend on the fixed truth and read length. The full rational-potential equivalence is now kernel-checked by [UnrestrictedPotentialCertificate.lean](../AssemblyP1/UnrestrictedPotentialCertificate.lean), **exact_multinomial_max_iff_potential**, via rational balanced-law maximality and integer shortest-walk potentials. Bellman--Ford complexity is not formalized. The general matching lower bound along multiples of the genome length is kernel-checked by **branching_lower_multiples**, with the exact-ML public theorem **unrestricted_branching_ml_sharp_multiples**.

- **All-excess finite-read reversal:** [DNAVariableLengthFamily.lean](../AssemblyP1/DNAVariableLengthFamily.lean) verifies the complete infinite family on actual DNA samples, including exact ratios, feasible full-overlap spellings and unrestricted attainment.
- **Optimized one-sided finite-read error bound:** [OneSidedMomentBound.lean](../AssemblyP1/OneSidedMomentBound.lean) and [OneSidedSupportMismatch.lean](../AssemblyP1/OneSidedSupportMismatch.lean) verify the finite-sample moment refinement, support restriction and strict support-mismatch example. The exact pairwise and finite-family root limits are kernel-checked in [OneSidedRateLimit.lean](../AssemblyP1/OneSidedRateLimit.lean), with the boundary case in [OneSidedExactRate.lean](../AssemblyP1/OneSidedExactRate.lean), analytic tilt in [OneSidedTilt.lean](../AssemblyP1/OneSidedTilt.lean), and concentration in [TiltConcentration.lean](../AssemblyP1/TiltConcentration.lean).


## Noisy reads (known length)

[NoisyReadModel.lean](../AssemblyP1/NoisyReadModel.lean) implements the
known four-letter symmetric substitution channel, proves stochasticity,
composition, explicit algebraic inversion away from ε=3/4, uniformity
at ε=3/4 and zero-noise compatibility. It uses actual circular-genome
read laws and extended-real population log-likelihood.
[NoisyRecovery.lean](../AssemblyP1/NoisyRecovery.lean) uses a bounded
signed inverse coordinate statistic and Cauchy--Schwarz to obtain
a noise-dependent Hellinger separation bound. The exact multiset score
is compared with the ordered product using the positive shared
multinomial factor; the event is over iid noisy observations, not
latent read starts. All same-length nonrotations are included.

The public theorems in MainResults.lean include
noisy_population_version, noisy_population_unique_iff, noisy_decay_rate,
noisy_failure_root, noisy_failure_base_lt_one, noisy_error_classification and noisy_nonidentifiability. The sharp interior
order is expressed in Mathlib Theta notation via
[AsymptoticReadModel.lean](../AssemblyP1/AsymptoticReadModel.lean);
the classification includes endpoints. The clean counterpart is
clean_decay_rate. The explicit finite-sample noisy bound remains
Headlines.noisy_explicit_failure_bound. All error events are simultaneous
and count ties as failure. The paper's degree-dependent pairwise
near-singular asymptotics, marginal affinity refinement and monotone
exact asymptotic exponent at fixed interior noise rates are analytical
derivations, separately marked as paper proofs. Channel injectivity
also transfers the bounded and geometric-prior criteria without new
noisy-specific Lean theorems. The independent noisy-model verifier
checks selected distinguishing-order examples and prefix marginals.


## Computational versus statistical optimality

The manuscript's worst-case hardness proposition is a paper proof
using the published equal-length binary shortest-superstring hardness
result of Vassilevska (2005). It is not a new Lean principal theorem.
The error-free reduction uses a separating marker read and an explicit
length bound; the noisy reduction chooses a positive rational mismatch
rate with polynomial bit length. The latter does not assert hardness
for a fixed nonzero rate. The reductions establish hardness of exact
optimization, not of matching the fixed-truth statistical recovery rate.
