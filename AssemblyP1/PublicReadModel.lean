import AssemblyP1.FiniteProductMass
import AssemblyP1.ResearchAnswers
import AssemblyP1.DNABoundedReadModel
import AssemblyP1.DNAMolecules
import AssemblyP1.ResearchOrientedRigidity

/-!
# Readable public mathematical vocabulary

A nonempty finite sample carries its size and positivity as data.
PossiblyEmptyReadSample and IndexedReadSample permit zero reads.
A population is the unique uniform-start distribution of its truth;
its likelihood is expected log likelihood, with negative infinity allowed.

Statistical predicates describe ordinary maximizers, ties, probability
limits and almost-sure eventual events. They do not encode whole theorems.
-/

namespace AssemblyP1.SourceFaithfulIs.Genome

open ResearchQuestions

/-- Not a proper power of a shorter circular word. -/
def IsPrimitive (S : DNAGenome) : Prop :=
  PopulationReduction.IsPrimitive S.sym

/-- Every overlap window of length L-1 has a distinct start. -/
def HasDistinctOverlapWindows (S : DNAGenome) (L : ℕ) : Prop :=
  Function.Injective (S.window (L-1))

end AssemblyP1.SourceFaithfulIs.Genome

namespace AssemblyP1.PublicReadModel
open SourceFaithfulIs ResearchQuestions ResearchPopulation
open ResearchStatistics ResearchRecovery ResearchOrientedRigidity
open DNAReadModel DNABoundedReadModel ExactReadLikelihood
open Filter MeasureTheory IidStreamMeasure
open scoped Classical BigOperators Topology

/-- A finite generated observation, allowing zero reads. Used by results
whose statements include the empty experiment. -/
structure PossiblyEmptyReadSample (S : DNAGenome) (L : ℕ) where
  size : ℕ
  starts : Fin size → Fin S.len

namespace PossiblyEmptyReadSample

/-- Lossless conversion to the technical size-indexed representation. -/
def indexed {S : DNAGenome} {L : ℕ} (R : PossiblyEmptyReadSample S L) :
    ResearchQuestions.IndexedReadSample S L R.size := ⟨R.starts⟩

/-- Lossless conversion from the technical representation. -/
def ofIndexed {S : DNAGenome} {L n : ℕ}
    (R : ResearchQuestions.IndexedReadSample S L n) : PossiblyEmptyReadSample S L :=
  ⟨n, R.starts⟩

@[simp] theorem indexed_ofIndexed {S : DNAGenome} {L n : ℕ}
    (R : ResearchQuestions.IndexedReadSample S L n) :
    (ofIndexed R).indexed = R := by cases R; rfl

@[simp] theorem ofIndexed_indexed {S : DNAGenome} {L : ℕ}
    (R : PossiblyEmptyReadSample S L) : ofIndexed R.indexed = R := by cases R; rfl

def reads {S : DNAGenome} {L : ℕ} (R : PossiblyEmptyReadSample S L) :
    DNAReadTuple L R.size := R.indexed.reads

def observed {S : DNAGenome} {L : ℕ} (R : PossiblyEmptyReadSample S L) :
    Finset (DNARead L) := R.indexed.observed

/-- Candidate-length exact multinomial likelihood. -/
def likelihood {S : DNAGenome} {L : ℕ} (R : PossiblyEmptyReadSample S L) (D : DNAGenome) : ℚ :=
  R.indexed.likelihood D

def moleculeLikelihood {S : DNAGenome} {L : ℕ} (R : PossiblyEmptyReadSample S L)
    (D : DNAGenome) : ℚ := DNAMolecules.moleculeLikelihood R.indexed D

/-- Product of read probabilities before the common multinomial factor. -/
noncomputable def orderedLikelihood {S : DNAGenome} {L : ℕ}
    (R : PossiblyEmptyReadSample S L) (p : DNARead L → ℝ) : ℝ :=
  ∏ i, p (R.reads i)

/-- Multiset probability under a normalized read law. -/
noncomputable def lawLikelihood {S : DNAGenome} {L : ℕ}
    (R : PossiblyEmptyReadSample S L) (p : DNARead L → ℝ) : ℝ :=
  (multinomialFactor L R.size R.reads:ℝ) * R.orderedLikelihood p

def moleculeCounts {S : DNAGenome} {L : ℕ} (R : PossiblyEmptyReadSample S L)
    (v : DNARead L) : ℕ := (DNAMolecules.encoding L).counts R.indexed v

end PossiblyEmptyReadSample

/-- A nonempty finite realized sample of oriented length-L reads from S.
The actual sampled starts and their multiplicities are retained. -/
structure ReadSample (S : DNAGenome) (L : ℕ) where
  size : ℕ
  starts : Fin size → Fin S.len
  size_pos : 0 < size

namespace ReadSample

/-- Forget only the nonemptiness proof, not any observed data. -/
def toPossiblyEmpty {S : DNAGenome} {L : ℕ} (R : ReadSample S L) :
    PossiblyEmptyReadSample S L := ⟨R.size, R.starts⟩

/-- Recover a nonempty observation from an empty-inclusive sample. -/
def ofPossiblyEmpty {S : DNAGenome} {L : ℕ}
    (R : PossiblyEmptyReadSample S L) (hn : 0 < R.size) : ReadSample S L :=
  ⟨R.size, R.starts, hn⟩

@[simp] theorem toPossiblyEmpty_ofPossiblyEmpty {S : DNAGenome} {L : ℕ}
    (R : PossiblyEmptyReadSample S L) (hn : 0 < R.size) :
    (ofPossiblyEmpty R hn).toPossiblyEmpty = R := by cases R; rfl

@[simp] theorem ofPossiblyEmpty_toPossiblyEmpty {S : DNAGenome} {L : ℕ}
    (R : ReadSample S L) : ofPossiblyEmpty R.toPossiblyEmpty R.size_pos = R := by
  cases R; rfl

/-- Lossless conversion to the technical size-indexed representation. -/
def indexed {S : DNAGenome} {L : ℕ} (R : ReadSample S L) :
    ResearchQuestions.IndexedReadSample S L R.size := ⟨R.starts⟩

/-- Lossless conversion from the technical representation. -/
def ofIndexed {S : DNAGenome} {L n : ℕ}
    (R : ResearchQuestions.IndexedReadSample S L n) (hn : 0 < n) : ReadSample S L :=
  ⟨n, R.starts, hn⟩

@[simp] theorem indexed_ofIndexed {S : DNAGenome} {L n : ℕ}
    (R : ResearchQuestions.IndexedReadSample S L n) (hn : 0 < n) :
    (ofIndexed R hn).indexed = R := by cases R; rfl

@[simp] theorem ofIndexed_indexed {S : DNAGenome} {L : ℕ}
    (R : ReadSample S L) : ofIndexed R.indexed R.size_pos = R := by cases R; rfl

def reads {S : DNAGenome} {L : ℕ} (R : ReadSample S L) :
    DNAReadTuple L R.size := R.indexed.reads

def observed {S : DNAGenome} {L : ℕ} (R : ReadSample S L) :
    Finset (DNARead L) := R.indexed.observed

def HistoricallyBridged {S : DNAGenome} {L : ℕ} (R : ReadSample S L) : Prop :=
  R.indexed.HistoricallyBridged

def PlacementBridged {S : DNAGenome} {L : ℕ} (R : ReadSample S L) : Prop :=
  R.indexed.PlacementBridged

/-- Candidate-length exact multinomial likelihood. -/
def likelihood {S : DNAGenome} {L : ℕ} (R : ReadSample S L) (D : DNAGenome) : ℚ :=
  R.indexed.likelihood D

/-- Distinct fixed-reference-length product-binomial surrogate. -/
def binomialScore {S : DNAGenome} {L : ℕ} (R : ReadSample S L) (D : DNAGenome) : ℚ :=
  R.indexed.binomialScore D

def RawOverlapCandidate {S : DNAGenome} {L : ℕ} (R : ReadSample S L)
    (D : DNAGenome) : Prop := ResearchQuestions.RawOverlapCandidate R.indexed D

def ObservedGraphConnected {S : DNAGenome} {L : ℕ} (R : ReadSample S L) : Prop :=
  ResearchAnswers.ObservedGraphConnected R.indexed

def CommonOrientedCircuitCandidates {S : DNAGenome} {L : ℕ} (R : ReadSample S L)
    (D : DNAGenome) (minimumOverlap : ℕ) : Prop :=
  ResearchOrientedRigidity.CommonOrientedCircuitCandidates R.indexed D minimumOverlap

def MoleculeCircuitCandidate {S : DNAGenome} {L : ℕ} (R : ReadSample S L)
    (D : DNAGenome) : Prop := DNAMolecules.MoleculeCircuitCandidate R.indexed D

def PerOccurrenceFeasible {S : DNAGenome} {L : ℕ} (R : ReadSample S L)
    (D : DNAGenome) : Prop := DNAMolecules.PerOccurrenceFeasible R.indexed D

def moleculeLikelihood {S : DNAGenome} {L : ℕ} (R : ReadSample S L)
    (D : DNAGenome) : ℚ := DNAMolecules.moleculeLikelihood R.indexed D

def moleculeBinomialScore {S : DNAGenome} {L : ℕ} (R : ReadSample S L)
    (D : DNAGenome) : ℚ := DNAMolecules.moleculeBinomialScore R.indexed D

/-- Product of read probabilities before the common multinomial factor. -/
noncomputable def orderedLikelihood {S : DNAGenome} {L : ℕ}
    (R : ReadSample S L) (p : DNARead L → ℝ) : ℝ :=
  ∏ i, p (R.reads i)

/-- Multiset probability under a normalized read law. -/
noncomputable def lawLikelihood {S : DNAGenome} {L : ℕ}
    (R : ReadSample S L) (p : DNARead L → ℝ) : ℝ :=
  (multinomialFactor L R.size R.reads:ℝ) * R.orderedLikelihood p

def moleculeCounts {S : DNAGenome} {L : ℕ} (R : ReadSample S L)
    (v : DNARead L) : ℕ := (DNAMolecules.encoding L).counts R.indexed v

end ReadSample

/-- The population of uniform-start oriented reads from S at length L.
There is exactly one population for each S and L; no arbitrary read law
can be inserted. The parameter S is the generating truth, not a candidate. -/
inductive Population (S : DNAGenome) (L : ℕ) : Type where
  | generated : Population S L

namespace Population

instance {S : DNAGenome} {L : ℕ} : Subsingleton (Population S L) :=
  ⟨fun a b => by cases a; cases b; rfl⟩

noncomputable def distribution {S : DNAGenome} {L : ℕ}
    (_R : Population S L) : DNARead L → ℝ := readLaw S L

def support {S : DNAGenome} {L : ℕ} (_R : Population S L) :
    Finset (DNARead L) := readSupport S L

/-- Historical bridging evaluated on all possible true read types. -/
def HistoricallyBridged {S : DNAGenome} {L : ℕ} (R : Population S L) : Prop :=
  HistoricalSharedEndpoint.Feasible S L R.support

/-- Expected log likelihood, with negative infinity for support mismatch.
This is the population analogue of finite likelihood rankings. -/
noncomputable def likelihood {S : DNAGenome} {L : ℕ} (_R : Population S L)
    (D : DNAGenome) : WithBot ℝ := populationLikelihood S D L

/-- Probability of an event on n iid observed reads from the population.
The event uses observed strings, not unobservable start positions. -/
noncomputable def probability {S : DNAGenome} {L : ℕ} (_R : Population S L)
    (n : ℕ) (E : DNAReadTuple L n → Prop) : ℝ :=
  ResearchStatistics.probability S L n E

/-- A sequence of sample events has probabilities converging to p. -/
def ProbabilityTendsTo {S : DNAGenome} {L : ℕ} (R : Population S L)
    (E : ∀ n, DNAReadTuple L n → Prop) (p : ℝ) : Prop :=
  Tendsto (fun n => R.probability n (E n)) atTop (𝓝 p)

/-- An event holds almost surely on the actual infinite iid read stream. -/
def AlmostSurely {S : DNAGenome} {L : ℕ} (_R : Population S L)
    (E : DNAReadStream L → Prop) : Prop := ∀ᵐ x ∂readStream S L, E x

/-- Eventually every prefix of the same iid stream satisfies the event,
almost surely (strong consistency, not just convergence in probability). -/
def AlmostSurelyEventually {S : DNAGenome} {L : ℕ} (R : Population S L)
    (E : ∀ n, DNAReadTuple L n → Prop) : Prop :=
  R.AlmostSurely (fun x => ∃ N, ∀ n ≥ N, E n (readPrefix n x))

/-- Almost surely, the estimator's validity condition holds at every prefix
and the success condition holds at every sufficiently long prefix.
For MAP, validity is positive predictive mass. -/
def AlmostSurelyValidAndEventually {S : DNAGenome} {L : ℕ} (R : Population S L)
    (valid success : ∀ n, DNAReadTuple L n → Prop) : Prop :=
  R.AlmostSurely (fun x =>
    (∀ n, valid n (readPrefix n x)) ∧
    ∃ N, ∀ n ≥ N, success n (readPrefix n x))

end Population

/-- Probabilities of a fixed sample event, indexed by the number of reads
minus one: probability n is for n+1 independent uniform genomic starts.
This indexing ensures that the bound variable is always a ReadSample. -/
structure SampleProbabilitySequence where
  probability : ℕ → ℝ

/-- The failure probability is O(exp(-c m)) for some c > 0, where m is
the positive sample size. Both sides of the probability bound are explicit. -/
def SampleProbabilitySequence.TendsToOneExponentially
    (P : SampleProbabilitySequence) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ,
    1 - C * Real.exp (-c * (n+1 : ℝ)) ≤ P.probability n ∧
    P.probability n ≤ 1

/-- The event is evaluated on actual generated samples, including their
starts. All tuples of n+1 starts have the independent uniform-start law. -/
noncomputable def Population.sampleProbabilities {S : DNAGenome} {L : ℕ}
    (_R : Population S L) (E : ReadSample S L → Prop) : SampleProbabilitySequence :=
  ⟨fun n => FiniteReadRecovery.eventProb (fun _ : Fin S.len => 1 / (S.len : ℝ))
    (n+1) (fun starts => E ⟨n+1,starts,Nat.succ_pos n⟩)⟩

/-- Binder notation for a sequence of probabilities of finite sample events,
not the probability of a deterministic population-level proposition. -/
syntax "ProbabilityOf " ident " from " term " that " term : term
macro_rules
  | `(ProbabilityOf $r:ident from $R that $event) =>
      `(Population.sampleProbabilities $R (fun $r => $event))

/-- When an event depends only on the observed strings, its probability on
actual sampled starts is exactly its probability in the read-tuple model.
The coordinatewise product pushforward preserves multiplicity. -/
theorem Population.sampleProbabilities_eq_observed {S : DNAGenome} {L : ℕ}
    (R : Population S L) (E : ReadSample S L → Prop) (n : ℕ)
    (F : DNAReadTuple L (n+1) → Prop)
    (h : ∀ starts : Fin (n+1) → Fin S.len,
      E ⟨n+1,starts,Nat.succ_pos n⟩ ↔ F (fun i => S.window L (starts i))) :
    (R.sampleProbabilities E).probability n = R.probability (n+1) F := by
  classical
  let p : Fin (n+1) → Fin S.len → ℝ := fun _ _ => 1 / (S.len : ℝ)
  let g : Fin (n+1) → Fin S.len → DNARead L := fun _ t => S.window L t
  have hpush : FiniteProductMass.push p g = fun _ => readLaw S L := by
    funext i w
    unfold FiniteProductMass.push readLaw FiniteReadRecoveryGenome.circularReadPMF
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : S.window L t = w <;> simp [p,g,ht]
  change FiniteReadRecovery.eventProb (fun _ : Fin S.len => 1 / (S.len : ℝ))
    (n+1) (fun starts => E ⟨n+1,starts,Nat.succ_pos n⟩) =
    FiniteReadRecovery.eventProb (readLaw S L) (n+1) F
  calc
    _ = ∑ starts : Fin (n+1) → Fin S.len,
        FiniteProductMass.weight p starts *
          (if F (fun i => g i (starts i)) then (1:ℝ) else 0) := by
      unfold FiniteReadRecovery.eventProb
      apply Finset.sum_congr rfl
      intro starts _
      by_cases hf : F (fun i => g i (starts i))
      · have he := (h starts).mpr hf
        simp [he,hf,p,FiniteProductMass.weight,FiniteReadRecovery.tupleLikelihood]
      · have he : ¬ E ⟨n+1,starts,Nat.succ_pos n⟩ := fun he => hf ((h starts).mp he)
        simp [he,hf]
    _ = ∑ t : DNAReadTuple L (n+1),
        FiniteProductMass.weight (FiniteProductMass.push p g) t *
          (if F t then (1:ℝ) else 0) :=
      (FiniteProductMass.expectation_push p g (fun t => if F t then (1:ℝ) else 0)).symm
    _ = _ := by
      rw [hpush]
      unfold FiniteReadRecovery.eventProb
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : F t <;>
        simp [ht,FiniteProductMass.weight,FiniteReadRecovery.tupleLikelihood]

/-- Complementary observed events exhaust the iid probability space. -/
theorem Population.probability_add_complement {S : DNAGenome} {L : ℕ}
    (R : Population S L) (n : ℕ) (F : DNAReadTuple L n → Prop) :
    R.probability n F + R.probability n (fun r => ¬ F r) = 1 := by
  classical
  unfold Population.probability ResearchStatistics.probability
  rw [← FiniteReadRecovery.eventProb_univ (readLaw S L) n
    (FiniteReadRecoveryGenome.circularReadPMF_isPmf S L)]
  unfold FiniteReadRecovery.eventProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : F r <;> simp [h]

/-- A candidate maximizes a score; ties are allowed. -/
def IsMaximizer {C V : Type} [LE V] (score : C → V) (truth : C) : Prop :=
  ∀ D, score D ≤ score truth

/-- A score has a maximizer in its declared candidate type. -/
def HasMaximizer {C V : Type} [LE V] (score : C → V) : Prop :=
  ∃ M, IsMaximizer score M

/-- Every distinct candidate has strictly smaller score. The candidate
type must already encode any required equivalence, such as rotation. -/
def IsUniqueMaximizer {C V : Type} [LT V] (score : C → V) (truth : C) : Prop :=
  ∀ D, D ≠ truth → score D < score truth

/-- A distinct candidate ties or beats the truth. -/
def HasWrongCompetitor {C V : Type} [LE V] (score : C → V) (truth : C) : Prop :=
  ∃ D, D ≠ truth ∧ score truth ≤ score D

/-- The exact multiset score as a function of candidate genome. -/
def likelihoodOf {L n : ℕ} (reads : DNAReadTuple L n) (D : DNAGenome) : ℚ :=
  readLikelihood D reads

/-- Exact multiset score on rotation classes within the ceiling B. -/
noncomputable def boundedLikelihood {L n : ℕ} (B : ℕ)
    (reads : DNAReadTuple L n) (D : BoundedGenomeClass B) : ℝ :=
  boundedClassLikelihood D reads

/-- Historical bridging on observed strings, independent of actual starts. -/
def ObservedBridging {L n : ℕ} (S : DNAGenome) (reads : DNAReadTuple L n) : Prop :=
  BridgingEvent S L n reads

/-- Some nonrotation of the known length ties or beats the truth. -/
def KnownLengthWrongML {L n : ℕ} (S : DNAGenome) (reads : DNAReadTuple L n) : Prop :=
  ResearchStatistics.KnownLengthError S L n reads

/-- Positive prior predictive mass, equivalently positive total
unnormalized geometric posterior score. -/
def PositiveMarginal {L n : ℕ} (β : ℝ) (reads : DNAReadTuple L n) : Prop :=
  0 < ∑' D : GenomeClass, geometricScore β reads D

/-- An attained MAP solution with positive joint score. -/
def HasGeometricMAP {L n : ℕ} (β : ℝ) (reads : DNAReadTuple L n) : Prop :=
  ∃ M : GenomeClass, 0 < geometricScore β reads M ∧
    IsMaximizer (geometricPosterior β reads) M

end AssemblyP1.PublicReadModel
