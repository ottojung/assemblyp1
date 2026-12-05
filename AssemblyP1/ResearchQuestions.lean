import AssemblyP1.ExactReadLikelihood
import AssemblyP1.HistoricalSharedEndpoint
import AssemblyP1.OrientedRigidity
import AssemblyP1.PopulationReduction
import AssemblyP1.RawOverlapSpelling

/-!
# Research questions: error-free oriented circular reads

These propositions describe the experiment and the competing genomes
independently of the existence of any example or proof. They use the
same genome, bridging and likelihood definitions as the technical library.
A sample is a tuple of actual starts, so every observed read is generated
by the truth and repeated starts retain their multiplicities.

"Maximizer" allows ties. A strict counterexample therefore also refutes
a guarantee of unique recovery. The historical matched-string predicate
and the sampled-placement predicate are deliberately distinct.
-/
namespace AssemblyP1.ResearchQuestions

open SourceFaithfulIs ExactReadLikelihood

/-- The four nucleotide symbols. Their finite-type representation is an
implementation detail, not part of the headline theorem statements. -/
abbrev DNA := Fin 4

/-- A nonempty circular DNA genome. -/
abbrev DNAGenome := Genome DNA

/-- An oriented DNA read of length L. -/
abbrev DNARead (L : ℕ) := Fin L → DNA

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A realized error-free sequencing experiment, with no arbitrary observed
counts detached from the genome or the actual sampled starts. -/
structure IndexedReadSample (S : Genome α) (L n : ℕ) where
  starts : Fin n → Fin S.len

namespace IndexedReadSample

def reads {S : Genome α} {L n : ℕ} (R : IndexedReadSample S L n) :
    Fin n → Fin L → α := fun i => S.window L (R.starts i)

def observed {S : Genome α} {L n : ℕ} (R : IndexedReadSample S L n) :
    Finset (Fin L → α) := Finset.univ.image R.reads

def placements {S : Genome α} {L n : ℕ} (R : IndexedReadSample S L n) :
    Finset (Fin S.len) := Finset.univ.image R.starts

/-- The common regime in the paper's deterministic finite-read questions. -/
def Valid {S : Genome α} {L n : ℕ} (_R : IndexedReadSample S L n) : Prop :=
  2 ≤ L ∧ L ≤ S.len ∧ 0 < n

/-- Historical matched-string coverage and bridging (including shared endpoint). -/
def HistoricallyBridged {S : Genome α} {L n : ℕ} (R : IndexedReadSample S L n) : Prop :=
  HistoricalSharedEndpoint.Feasible S L R.observed

/-- Coverage and bridging evaluated on the actual sampled placements. -/
def PlacementBridged {S : Genome α} {L n : ℕ} (R : IndexedReadSample S L n) : Prop :=
  InformationFeasible S L R.placements

/-- Exact multinomial likelihood with the candidate's own length. -/
def likelihood {S : Genome α} {L n : ℕ} (R : IndexedReadSample S L n)
    (D : Genome α) : ℚ :=
  exactMultinomialLikelihood D L n R.reads

/-- Product-binomial surrogate at the truth's externally supplied length.
This is not the exact multinomial likelihood. -/
def binomialScore {S : Genome α} {L n : ℕ} (R : IndexedReadSample S L n)
    (D : Genome α) : ℚ :=
  productBinomialLikelihood D L n S.len R.reads

end IndexedReadSample

/-- Complete oriented read-type support, including all circular starts. -/
def readSupport (D : Genome α) (L : ℕ) : Finset (Fin L → α) :=
  Finset.univ.image (D.window L)

/-- Truth is at least as likely as every circular candidate. -/
def IsMaximumLikelihood {S : Genome α} {L n : ℕ} (R : IndexedReadSample S L n) : Prop :=
  ∀ D : Genome α, R.likelihood D ≤ R.likelihood S

/-- Truth is at least as likely as every same-length circular candidate. -/
def IsMaximumLikelihoodAtKnownLength {S : Genome α} {L n : ℕ}
    (R : IndexedReadSample S L n) : Prop :=
  ∀ D : Genome α, D.len = S.len → R.likelihood D ≤ R.likelihood S

/-- Fixed-reference-length binomial maximality among same-length candidates. -/
def IsBinomialMaximumAtKnownLength {S : Genome α} {L n : ℕ}
    (R : IndexedReadSample S L n) : Prop :=
  ∀ D : Genome α, D.len = S.len → R.binomialScore D ≤ R.binomialScore S

/-- The original deterministic question in the historical oriented
exact-likelihood model, with unrestricted candidate length. -/
def HistoricalBridgingImpliesML (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.HistoricallyBridged → IsMaximumLikelihood R

/-- Does supplying the true length restore the deterministic guarantee? -/
def HistoricalBridgingImpliesKnownLengthML
    (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.HistoricallyBridged → IsMaximumLikelihoodAtKnownLength R

/-- A stronger observation hypothesis: every true read type is observed. -/
def CompleteHistoricalBridgingImpliesKnownLengthML
    (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.HistoricallyBridged → R.observed = readSupport S L →
      IsMaximumLikelihoodAtKnownLength R

/-- The historical known-length question for the distinct binomial surrogate. -/
def HistoricalBridgingImpliesKnownLengthBinomial
    (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.HistoricallyBridged → IsBinomialMaximumAtKnownLength R

/-- The sampled-placement version of the known-length question. -/
def PlacementBridgingImpliesKnownLengthML
    (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.PlacementBridged → IsMaximumLikelihoodAtKnownLength R

/-- The sampled-placement version for the distinct binomial surrogate. -/
def PlacementBridgingImpliesKnownLengthBinomial
    (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.PlacementBridged → IsBinomialMaximumAtKnownLength R

/-- A candidate is the truth up to rotation, at the same length. The equality
witness aligns the two dependent Fin domains; it is not an extra assumption. -/
def IsRotation (D S : Genome α) : Prop :=
  ∃ h : D.len = S.len,
    PopulationReduction.RotEquiv S.len_pos (fun i => D.sym (Fin.cast h.symm i)) S.sym

/-- A candidate has exactly the observed types, not merely a superset. -/
def ObservedOnly {S : Genome α} {L n : ℕ} (R : IndexedReadSample S L n)
    (D : Genome α) : Prop :=
  readSupport D L = R.observed

/-- The affirmative structural question: any feasible same-length observed-only
candidate is a rotation of the truth. Feasibility is not asserted to exist. -/
def HistoricalObservedOnlyUnique (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.HistoricallyBridged →
      ∀ D : Genome α, D.len = S.len → ObservedOnly R D → IsRotation D S

/-- Compare the two historical reconstruction predicates on actual samples. -/
def HistoricalImpliesPlacement (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.HistoricallyBridged → R.PlacementBridged

def PlacementImpliesHistorical (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.PlacementBridged → R.HistoricallyBridged

/-- Even incomplete observed support might be sufficient to guarantee ML. -/
def PartialHistoricalBridgingImpliesKnownLengthML
    (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.HistoricallyBridged → R.observed ⊂ readSupport S L →
      IsMaximumLikelihoodAtKnownLength R

/-- On the actual read sample, a candidate with the same length and the
same observed-only full-overlap support has the full true read support,
the same multiplicity of every read type, and the same circular spelling. -/
def HistoricalObservedOnlyRecovery (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.HistoricallyBridged →
      ∀ D : Genome α, D.len = S.len → ObservedOnly R D →
        R.observed = readSupport S L ∧
        (∀ w, readCount D L w = readCount S L w) ∧ IsRotation D S

/-- The candidate spells a spanning closed walk in the raw positive-overlap
read graph. This does not assert survival under MB09's transitive reduction. -/
def RawOverlapCandidate {S : Genome α} {L n : ℕ} (R : IndexedReadSample S L n)
    (D : Genome α) : Prop :=
  ∃ (k : ℕ) (p : Fin (k+1) → Fin D.len) (adv : Fin (k+1) → ℕ),
    RawOverlapSpelling.RawSpellingCertificate D L R.observed k p adv

/-- The deterministic conjecture even if both truth and competitor must
have a spanning raw positive-overlap spelling at the known length. -/
def HistoricalRawOverlapImpliesKnownLengthML
    (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Genome α) (L n : ℕ) (R : IndexedReadSample S L n),
    R.Valid → R.HistoricallyBridged → RawOverlapCandidate R S →
    ∀ D : Genome α, D.len = S.len → RawOverlapCandidate R D →
      R.likelihood D ≤ R.likelihood S

end AssemblyP1.ResearchQuestions
