import AssemblyP1.Headlines

/-!
# The Most Likely Genome: main results

Start with finite-sample statistical optimality under a uniform prior, then
the historical known-length question, its population formulation
and the distinction between maximality and uniqueness. The structural
criteria identify the role of the spectrum fibre and the gcd of read counts;
statistical and Bayesian results then describe recovery in each universe.

ReadSample S L is nonempty, with size R.size.
PossiblyEmptyReadSample S L permits zero reads.
Population S L is the unique uniform-start population of S.
Both have R.likelihood D: exact finite multiset probability or population
expected log likelihood, respectively (negative infinity allowed).
PublicReadModel.lean defines the shared vocabulary. Headlines.lean is the
extended index, including placement-based circuit recovery, detailed
observed-only spectrum recovery and the rational potential certificate.
No proof is hidden behind a whole-theorem proposition.
-/
namespace AssemblyP1.MainResults

open SourceFaithfulIs ResearchPopulation ResearchStatistics
open ResearchQuestions
open PublicReadModel NoisyReadModel
open DNAReadModel DNABoundedReadModel ExactReadLikelihood
open OrientedRigidity RationalBalancedDensity UnrestrictedRationalFlowMax UnrestrictedFlowSupremum
open GenomeSpectrumFibre SpectrumFibreBurnside
open GenomeAverageOptimality
open scoped Classical BigOperators

/-! ## Statistical optimality of maximum likelihood reconstruction -/

/-- At every sample size, an exact clean-read ML rule exists and dominates every deterministic reconstruction algorithm under a uniform rotation-class prior. -/
theorem maximum_likelihood_optimal (B L n : ℕ) (C : CandidateFamily B) (hC : C.Nonempty) :
    (∀ r (D : ↥C), boundedClassLikelihood D.val r ≤
      boundedClassLikelihood (maximumLikelihood C hC 0 L n r).val r) ∧
    ∀ A : DNAReadTuple L n → ↥C,
      averageAccuracy C 0 L n A ≤
        averageAccuracy C 0 L n (maximumLikelihood C hC 0 L n) :=
  Headlines.maximum_likelihood_optimal B L n C hC

/-- No randomized clean-read reconstruction algorithm can outperform exact ML on average. -/
theorem maximum_likelihood_optimal_randomized (B L n : ℕ) (C : CandidateFamily B) (hC : C.Nonempty) :
    ∀ A : DNAReadTuple L n → ↥C → ℝ,
      (∀ r D, 0 ≤ A r D) → (∀ r, ∑ D : ↥C, A r D = 1) →
      randomizedAverageAccuracy C 0 L n A ≤
        averageAccuracy C 0 L n (maximumLikelihood C hC 0 L n) :=
  Headlines.maximum_likelihood_optimal_randomized B L n C hC

/-- For every valid known symmetric substitution rate, exact noisy ML exists and dominates all deterministic reconstruction algorithms under the same prior. -/
theorem noisy_maximum_likelihood_optimal (B L n : ℕ) (C : CandidateFamily B) (hC : C.Nonempty)
    (ε : ℝ) (_h0 : 0 ≤ ε) (_h1 : ε ≤ 1) :
    (∀ r (D : ↥C), classMultinomialLikelihood ε D.val r ≤
      classMultinomialLikelihood ε (maximumLikelihood C hC ε L n r).val r) ∧
    ∀ A : DNAReadTuple L n → ↥C,
      averageAccuracy C ε L n A ≤
        averageAccuracy C ε L n (maximumLikelihood C hC ε L n) :=
  Headlines.noisy_maximum_likelihood_optimal B L n C hC ε _h0 _h1

/-- No randomized reconstruction algorithm using the same noisy reads can exceed exact noisy ML's average accuracy. -/
theorem noisy_maximum_likelihood_optimal_randomized (B L n : ℕ) (C : CandidateFamily B) (hC : C.Nonempty)
    (ε : ℝ) (_h0 : 0 ≤ ε) (_h1 : ε ≤ 1) :
    ∀ A : DNAReadTuple L n → ↥C → ℝ,
      (∀ r D, 0 ≤ A r D) → (∀ r, ∑ D : ↥C, A r D = 1) →
      randomizedAverageAccuracy C ε L n A ≤
        averageAccuracy C ε L n (maximumLikelihood C hC ε L n) :=
  Headlines.noisy_maximum_likelihood_optimal_randomized B L n C hC ε _h0 _h1

/-! ## I. The original question: known length -/

/-- Even knowing the genome length does not make historical bridging sufficient
for finite likelihood maximality. -/
theorem known_length_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) :=
  Headlines.known_length_conjecture_false

/-- The refutation persists for primitive truths even when every true read type is
observed. -/
theorem primitive_complete_support_conjecture_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → S.IsPrimitive →
      R.HistoricallyBridged → R.observed = readSupport S L →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S) :=
  Headlines.primitive_complete_support_conjecture_false

/-- Positive finite result: if a same-length observed-only candidate exists, it
has the truth's likelihood and rotation class. -/
theorem finite_version_true :
    ∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len → readSupport D L = R.observed →
        R.likelihood D = R.likelihood S ∧ IsRotation D S :=
  Headlines.finite_version_true

/-! ## II. Exact known-length population and statistical recovery -/

/-- The population formulation of the bridging implication is true. This asserts
maximality, not uniqueness or finite-sample consistency. -/
theorem population_version_true :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len →
      R.HistoricallyBridged →
      ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood S :=
  Headlines.population_version_true

/-- In fact Gibbs' inequality makes bridging unnecessary for population
maximality, even at unrestricted candidate lengths. -/
theorem population_version_true_without_bridging :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len →
      ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood S :=
  Headlines.population_version_true_without_bridging

/-- At known length, historical bridging guarantees population uniqueness
up to rotation, without requiring primitivity. -/
theorem population_version_unique :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len →
      R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D < R.likelihood S ∨ IsRotation D S :=
  Headlines.population_version_unique

/-- At the known length, the truth is the unique population maximizer
modulo rotations exactly when the spectrum fibre has one rotation class. -/
theorem population_version_unique_iff_identifiable :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len →
      (spectrumFibreCard S L = 1 ↔
        ∀ D : DNAGenome, D.len = S.len →
          R.likelihood D < R.likelihood S ∨ IsRotation D S) :=
  Headlines.population_version_unique_iff_identifiable

/-- At known length, strict likelihood recovery against any fixed
nonrotation succeeds with probability tending to one exponentially. -/
theorem decay_rate :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len →
      R.HistoricallyBridged →
      ∀ D : DNAGenome,
        D.len = S.len →
        (ProbabilityOf r from R that
          r.likelihood D < r.likelihood S ∨ IsRotation D S).TendsToOneExponentially :=
  Headlines.decay_rate

/-- The exact criterion for exponentially reliable unique ML recovery
at known length, simultaneously over all nonrotational competitors. -/
theorem decay_rate_iff_identifiable :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len →
      (spectrumFibreCard S L = 1 ↔
        (ProbabilityOf r from R that
          ∀ D : DNAGenome, D.len = S.len →
            r.likelihood D < r.likelihood S ∨ IsRotation D S).TendsToOneExponentially) :=
  Headlines.decay_rate_iff_identifiable

/-- The sharp strict-ML error order at known length, including ties. -/
theorem clean_decay_rate (S : DNAGenome) (L : ℕ) (R : Population S L) :
    (R.failureBase = 0 → ∀ n : ℕ, 0 < n → R.failureProbability n = 0) ∧
    (R.HasDominantBoundary →
      asymptotically of n function R.failureProbability n in Θ (R.failureBase^n)) ∧
    (0 < R.failureBase → ¬ R.HasDominantBoundary →
      asymptotically of n function R.failureProbability n in Θ (R.failureBase^n / Real.sqrt n)) :=
  Headlines.clean_decay_rate S L R

/-- The clean strict error has this exact exponential base. -/
theorem clean_failure_root (S : DNAGenome) (L : ℕ) (R : Population S L) :
    Filter.Tendsto (fun n : ℕ => (R.failureProbability n)^(1/(n:ℝ)))
      Filter.atTop (nhds R.failureBase) :=
  Headlines.clean_failure_root S L R

/-- An identifiable clean truth has a strictly subunit failure base. -/
theorem clean_failure_base_lt_one (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hf : spectrumFibreCard S L = 1) :
    R.failureBase < 1 :=
  Headlines.clean_failure_base_lt_one S L R hf

/-- If the known-length spectrum fibre is ambiguous, a single fixed
nonrotation ties the truth for every possible nonempty finite sample. -/
theorem same_length_nonidentifiability_persists :
    ∀ (S : DNAGenome) (L : ℕ),
      2 ≤ L → L ≤ S.len →
      spectrumFibreCard S L ≠ 1 →
      ∃ D : DNAGenome, D.len = S.len ∧ ¬ IsRotation D S ∧
        ∀ R : ReadSample S L, R.likelihood D = R.likelihood S :=
  Headlines.same_length_nonidentifiability_persists

/-- Even primitive genomes at known length can be indistinguishable without
bridging: AACAG and AAGAC at L = 2. -/
theorem same_length_population_nonidentifiability :
    ∃ (S D : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L ∧ L ≤ S.len ∧ S.IsPrimitive ∧ D.IsPrimitive ∧
      D.len = S.len ∧ ¬ R.HistoricallyBridged ∧
      ¬ IsRotation D S ∧ R.likelihood D = R.likelihood S :=
  Headlines.same_length_population_nonidentifiability

/-- At every read length at least two and genome length at least two greater,
a primitive genome can be identifiable without historical bridging, even at full support. -/
theorem same_length_population_identifiability_without_bridging :
    ∀ (G L : ℕ), 2 ≤ L → L+2 ≤ G →
      ∃ (S : DNAGenome) (R : Population S L),
        S.len = G ∧ S.IsPrimitive ∧ ¬ R.HistoricallyBridged ∧
          spectrumFibreCard S L = 1 :=
  Headlines.same_length_population_identifiability_without_bridging

/-- For primitive truths, full-support historical bridging is
equivalent to P2. -/
theorem historical_full_support_iff_p2 (S : DNAGenome) (L : ℕ)
    (R : Population S L) (hL : 2 ≤ L) (hLG : L ≤ S.len)
    (hprim : S.IsPrimitive) :
    R.HistoricallyBridged ↔
      PrimitiveP2 S L :=
  Headlines.historical_full_support_iff_p2 S L R hL hLG hprim

/-! Quantitative bridging bounds at the known length. -/

/-- At known length, bridging becomes likely and its joint event with wrong
likelihood ranking becomes exponentially unlikely. -/
theorem known_length_recovery (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hbridge : R.HistoricallyBridged) :
    (∀ n, R.probability n (fun r => ¬ ObservedBridging S r) ≤
      (S.len:ℝ)*(1-1/(S.len:ℝ))^n) ∧
    (∀ n, 0 < n →
      R.probability n (fun r => ObservedBridging S r ∧ KnownLengthWrongML S r) ≤
        (n+1:ℝ)^R.support.card * Real.exp (-(n:ℝ)/(S.len:ℝ))) :=
  Headlines.known_length_recovery S L R hL hLG hbridge

/-! ## III. Larger candidate universes and length information -/

/-- Exact spectrum-fibre enumeration in terms of directed weighted
in-arborescences and degree factorials, for any positive-degree root. -/
theorem spectrum_fibre_graph_count (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (r : Fin (L-1) → DNA) (hr : 0 < SpectrumBEST.capacityDegree (readCount S L) r) :
    (spectrumFibreCard S L:ℚ) =
      ∑ k ∈ (spectrumGcd (readCount S L)).divisors,
        (Nat.totient (spectrumGcd (readCount S L)/k):ℚ)/
          ((spectrumGcd (readCount S L)/k:ℕ):ℚ) *
          SpectrumBEST.bestWeight (SpectrumBEST.rayCapacity (readCount S L) k) r :=
  Headlines.spectrum_fibre_graph_count S L hL r hr

/-- The graph-factorial criterion for uniqueness at the truth's length. -/
theorem spectrum_fibre_graph_singleton (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (r : Fin (L-1) → DNA) (hr : 0 < SpectrumBEST.capacityDegree (readCount S L) r) :
    spectrumFibreCard S L = 1 ↔
      Nonbranching S L ∨
        (spectrumGcd (readCount S L) = 1 ∧
          SpectrumBEST.bestWeight (SpectrumBEST.rayCapacity (readCount S L) 1) r = 1) :=
  Headlines.spectrum_fibre_graph_singleton S L hL r hr

/-- The least length compatible with the exact read law is the total
mass of the gcd-reduced spectrum, and every compatible length is a multiple. -/
theorem shortest_same_law_length (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L) :
    (∃ D : DNAGenome, D.len = S.len / spectrumGcd (readCount S L) ∧
      readLaw D L = readLaw S L) ∧
    ∀ D : DNAGenome, readLaw D L = readLaw S L →
      S.len / spectrumGcd (readCount S L) ∣ D.len :=
  Headlines.shortest_same_law_length S L hL

/-- The exact structural test for identifiability under any length ceiling
containing the truth: singleton fibre, gcd one, and ceiling below double. -/
theorem bounded_length_structural_criterion (S : DNAGenome) (L B : ℕ)
    (hL : 2 ≤ L) (hG : S.len ≤ B) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      spectrumFibreCard S L = 1 ∧ spectrumGcd (readCount S L) = 1 ∧ B < 2*S.len :=
  Headlines.bounded_length_structural_criterion S L B hL hG

/-- In a singleton spectrum fibre, gcd-one is exactly primitivity. -/
theorem singleton_gcd_iff_primitive (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hf : spectrumFibreCard S L = 1) :
    spectrumGcd (readCount S L) = 1 ↔ S.IsPrimitive :=
  Headlines.singleton_gcd_iff_primitive S L hL hf

/-- Bounded identification requires one spelling, a primitive truth,
and a ceiling strictly below twice the true length. -/
theorem bounded_length_primitive_criterion (S : DNAGenome) (L B : ℕ)
    (hL : 2 ≤ L) (hG : S.len ≤ B) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      spectrumFibreCard S L = 1 ∧ S.IsPrimitive ∧ B < 2*S.len :=
  Headlines.bounded_length_primitive_criterion S L B hL hG

/-- A primitive bridgeable truth strictly beats all nonrotations shorter
than twice its length, even when the true length is not supplied. -/
theorem population_version_unique_bounded_length :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      2 ≤ L → L ≤ S.len → S.IsPrimitive → R.HistoricallyBridged →
      ∀ D : DNAGenome, D.len < 2*S.len → ¬ IsRotation D S →
        R.likelihood D < R.likelihood S :=
  Headlines.population_version_unique_bounded_length

/-- The length boundary is sharp: a doubled genome ties the truth for every read
length. -/
theorem doubled_length_nonidentifiability :
    ∀ (S : DNAGenome) (L : ℕ) (R : Population S L),
      ∃ D : DNAGenome, D.len = 2 * S.len ∧
        ¬ IsRotation D S ∧
        R.likelihood D = R.likelihood S :=
  Headlines.doubled_length_nonidentifiability

/-- An alternative structural restriction on competitors gives population
uniqueness without supplying a length bound. -/
theorem primitive_p2_population_theorem (S D : DNAGenome) (L : ℕ)
    (R : Population S L)
    (hL : 2 ≤ L) (hS : PrimitiveP2 S L) (hD : PrimitiveP2 D L) :
    R.likelihood D ≤ R.likelihood S ∧
    (R.likelihood D = R.likelihood S → IsRotation D S) :=
  Headlines.primitive_p2_population_theorem S D L R hL hS hD

/-- The exact identifiability criterion for population uniqueness at any
finite length ceiling that includes the truth. -/
theorem bounded_length_population_unique_iff_identifiable
    (S : DNAGenome) (L B : ℕ) (R : Population S L) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      ∀ D : DNAGenome, D.len ≤ B →
        R.likelihood D < R.likelihood S ∨ IsRotation D S :=
  Headlines.bounded_length_population_unique_iff_identifiable S L B R

/-- At bounded length, the exact criterion for exponential simultaneous
strict recovery is absence of any nonrotational same-law candidate. -/
theorem bounded_length_decay_iff_identifiable
    (S : DNAGenome) (L B : ℕ) (R : Population S L) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      (ProbabilityOf r from R that
        ∀ D : DNAGenome, D.len ≤ B →
          r.likelihood D < r.likelihood S ∨ IsRotation D S).TendsToOneExponentially :=
  Headlines.bounded_length_decay_iff_identifiable S L B R

/-- A ceiling that includes the truth gives almost-sure eventual
unique ML recovery iff no wrong candidate has the same read law. -/
theorem bounded_length_recovery_iff_identifiable
    (S : DNAGenome) (L B : ℕ) (R : Population S L) (hG : S.len ≤ B) :
    (∀ D : DNAGenome, D.len ≤ B → readLaw D L = readLaw S L → IsRotation D S) ↔
      R.AlmostSurelyEventually (fun _ r => IsUniqueMaximizer
        (boundedLikelihood B r) (boundedRotationClass S B hG)) :=
  Headlines.bounded_length_recovery_iff_identifiable S L B R hG

/-- A finite length ceiling below twice the truth length ensures attainment, an
exponential error bound and almost-sure eventual unique recovery. -/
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

/-! ## IV. Unified comparison and unrestricted recovery -/

/-- The unified recovery theorem: the same primitive bridgeable truth across known, bounded,
unrestricted and geometrically penalized length regimes. -/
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

/-- The unrestricted finite implication is false as well. -/
theorem finite_version_false :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → R.HistoricallyBridged →
      ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood S) :=
  Headlines.finite_version_false

/-- Unrestricted length: truth maximality tends to zero for branching truths, even
with bridging; distinct overlap windows give maximality, not unique selection. -/
theorem unrestricted_length_recovery (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (hprim : S.IsPrimitive) (hbridge : R.HistoricallyBridged) :
    R.ProbabilityTendsTo (fun _ r => IsMaximizer (likelihoodOf r) S)
      (if S.HasDistinctOverlapWindows L then 1 else 0) ∧
    (¬ S.HasDistinctOverlapWindows L →
      R.ProbabilityTendsTo (fun _ r => ObservedBridging S r ∧
        ¬ IsMaximizer (likelihoodOf r) S) 1) :=
  Headlines.unrestricted_length_recovery S L R hL hprim hbridge

/-- The exact criterion for geometric MAP is that the truth be the
unique shortest rotation class having its read law. -/
theorem geometric_prior_recovery_iff_identifiable
    (S : DNAGenome) (L : ℕ) (R : Population S L)
    (β : ℝ) (hβ : 0 < β) (hm : β < geometricPriorLimit) :
    (∀ D : DNAGenome, D.len ≤ S.len → readLaw D L = readLaw S L → IsRotation D S) ↔
      R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
        (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S)) :=
  Headlines.geometric_prior_recovery_iff_identifiable S L R β hβ hm

/-- A geometric length prior recovers exactly the genomes with a
singleton complete-spectrum fibre and gcd-one read counts. -/
theorem geometric_prior_structural_criterion (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (β : ℝ) (hβ : 0 < β) (hm : β < geometricPriorLimit) :
    (spectrumFibreCard S L = 1 ∧ spectrumGcd (readCount S L) = 1) ↔
      R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
        (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S)) :=
  Headlines.geometric_prior_structural_criterion S L R hL β hβ hm

/-- Geometric MAP eventually uniquely recovers exactly the primitive
genomes with a singleton complete-spectrum fibre. -/
theorem geometric_prior_primitive_criterion (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (β : ℝ) (hβ : 0 < β) (hm : β < geometricPriorLimit) :
    (spectrumFibreCard S L = 1 ∧ S.IsPrimitive) ↔
      R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
        (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S)) :=
  Headlines.geometric_prior_primitive_criterion S L R hL β hβ hm

/-- Exact asymptotic equivalence: no supplied ceiling is needed by MAP
to recover the same truths as ML with a ceiling equal to the true length. -/
theorem geometric_prior_iff_bounded_at_truth (S : DNAGenome) (L : ℕ) (R : Population S L)
    (β : ℝ) (hβ : 0 < β) (hm : β < geometricPriorLimit) :
    R.AlmostSurelyEventually (fun _ r => IsUniqueMaximizer
      (boundedLikelihood S.len r) (boundedRotationClass S S.len le_rfl)) ↔
    R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
      (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S)) :=
  Headlines.geometric_prior_iff_bounded_at_truth S L R β hβ hm

/-- Geometric length prior: attained MAP and almost-sure eventual unique recovery. -/
theorem geometric_prior_recovery (S : DNAGenome) (L : ℕ) (R : Population S L)
    (hL : 2 ≤ L) (hLG : L ≤ S.len) (hprim : S.IsPrimitive)
    (hbridge : R.HistoricallyBridged)
    (β : ℝ) (hβ : 0 < β) (hm : β < geometricPriorLimit) :
    (∀ n (r : DNAReadTuple L n), PositiveMarginal β r → HasGeometricMAP β r) ∧
    R.AlmostSurelyValidAndEventually (fun _ r => PositiveMarginal β r)
      (fun _ r => IsUniqueMaximizer (geometricPosterior β r) (rotationClass S)) :=
  Headlines.geometric_prior_recovery S L R hL hLG hprim hbridge β hβ hm

/-- The exact supremum over finite circular genomes equals the balanced-law
optimum. -/
theorem unrestricted_likelihood_supremum (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (R : PossiblyEmptyReadSample S L) :
    ∃ p : DNARead L → ℝ, RealBalancedLaw L p ∧
      (∀ q : DNARead L → ℝ, RealBalancedLaw L q →
        R.orderedLikelihood q ≤ R.orderedLikelihood p) ∧
      0 < R.orderedLikelihood p ∧
      IsLUB (Set.range fun D : DNAGenome => (R.likelihood D : ℝ))
        (R.lawLikelihood p) :=
  Headlines.unrestricted_likelihood_supremum S L hL R

/-- A rational connected balanced-law optimizer characterizes attainment. -/
theorem unrestricted_ml_attainment_iff (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (R : PossiblyEmptyReadSample S L) :
    HasMaximizer R.likelihood ↔
    (∃ q : DNARead L → ℚ, BalancedLaw L q ∧
      (∀ p : DNARead L → ℝ, RealBalancedLaw L p →
        R.orderedLikelihood p ≤ R.orderedLikelihood (fun w => (q w:ℝ))) ∧
      PopulationReduction.WeakConn winPrefix winSuffix
        (Finset.univ.filter fun w => 0 < q w)) :=
  Headlines.unrestricted_ml_attainment_iff S L hL R

/-- A finite valid sample may have no maximizing finite genome. -/
theorem unrestricted_ml_not_always_attained :
    ¬ (∀ (S : DNAGenome) (L : ℕ) (R : ReadSample S L),
      2 ≤ L → L ≤ S.len → S.IsPrimitive →
      ∃ M : DNAGenome, ∀ D : DNAGenome, R.likelihood D ≤ R.likelihood M) :=
  Headlines.unrestricted_ml_not_always_attained


/-! ## Noisy reads: the exact structural criterion and quantitative recovery -/

/-- The truth maximizes population likelihood under every valid known
symmetric substitution rate. No bridging assumption is needed. -/
theorem noisy_population_version :
    ∀ (ε : ℝ) (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L),
      0 ≤ ε → ε ≤ 1 → 2 ≤ L → L ≤ S.len →
      ∀ D : DNAGenome, D.len = S.len →
        R.likelihood D ≤ R.likelihood S :=
  Headlines.noisy_population_version

/-- At known length, independent symmetric substitution noise preserves
population identifiability except at the completely randomizing rate 3/4. -/
theorem noisy_population_unique_iff :
    ∀ (ε : ℝ) (S : DNAGenome) (L : ℕ) (R : NoisyPopulation ε S L),
      0 ≤ ε → ε ≤ 1 → 2 ≤ L → L ≤ S.len →
      ((ε ≠ 3/4 ∧ spectrumFibreCard S L = 1) ↔
        ∀ D : DNAGenome, D.len = S.len →
          R.likelihood D < R.likelihood S ∨ IsRotation D S) :=
  Headlines.noisy_population_unique_iff

/-- The sharp strict-ML error at informative interior substitution noise. -/
theorem noisy_decay_rate (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (h0 : 0 < ε) (h1 : ε < 1)
    (hne : ε ≠ 3/4) (hf : spectrumFibreCard S L = 1) :
    asymptotically of n function R.failureProbability n
      in Θ (R.failureBase^n / Real.sqrt n) :=
  Headlines.noisy_decay_rate ε S L R h0 h1 hne hf

/-- The exact exponential base at every valid substitution rate. -/
theorem noisy_failure_root (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Filter.Tendsto (fun n : ℕ => (R.failureProbability n)^(1/(n:ℝ)))
      Filter.atTop (nhds R.failureBase) :=
  Headlines.noisy_failure_root ε S L R h0 h1

/-- The exact failure base of an identifiable truth is below one. -/
theorem noisy_failure_base_lt_one (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hne : ε ≠ 3/4) (hf : spectrumFibreCard S L = 1) :
    R.failureBase < 1 :=
  Headlines.noisy_failure_base_lt_one ε S L R h0 h1 hne hf

/-- The complete sharp-error classification, including noise endpoints. -/
theorem noisy_error_classification (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (R.failureBase = 0 → ∀ n : ℕ, 0 < n → R.failureProbability n = 0) ∧
    (R.HasDominantBoundary →
      asymptotically of n function R.failureProbability n in Θ (R.failureBase^n)) ∧
    (0 < R.failureBase → ¬ R.HasDominantBoundary →
      asymptotically of n function R.failureProbability n in Θ (R.failureBase^n / Real.sqrt n)) :=
  Headlines.noisy_error_classification ε S L R h0 h1

/-- Uninformative noise or an ambiguous clean spectrum forces a wrong tie. -/
theorem noisy_nonidentifiability (ε : ℝ) (S : DNAGenome) (L : ℕ)
    (R : NoisyPopulation ε S L) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (h : ¬ (ε ≠ 3/4 ∧ spectrumFibreCard S L = 1)) :
    ∀ n : ℕ, R.failureProbability n = 1 :=
  Headlines.noisy_nonidentifiability ε S L R h0 h1 h

end AssemblyP1.MainResults
