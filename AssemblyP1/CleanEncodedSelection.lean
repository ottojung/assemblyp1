import AssemblyP1.CleanCandidateKeyTransfer
import AssemblyP1.CleanStreamSelection

/-! Stream candidate encodings, not explicit genomes. A large encoding
can be a validated count vector; the proof-only decoding is not used
by the scoring loop. Only the winning encoding is passed to realization. -/
namespace AssemblyP1.CleanEncodedSelection
set_option maxHeartbeats 1200000
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanCandidateFilter
open CleanCertifiedScore CleanLogPrecision CleanStreamSelection CleanEstimatorComposition
open CleanThreeBlockRule CleanCandidateKeyTransfer EmpiricalDivergence
open scoped Classical BigOperators

variable {X : Type}

noncomputable def decodeSelected (xs : List X) (score : X → Option ℤ)
    (decode : X → DNAGenome) (fallback : DNAGenome) : DNAGenome :=
  match scan score xs with
  | none => fallback
  | some (x,_) => decode x

/-- Realization is performed only after the streaming fold. This result
allows any implementation of realization with the indicated decoded
length and law; it need not produce the same spelling as a choice oracle. -/
theorem decodeSelected_valid (xs : List X) (score : X → Option ℤ)
    (decode : X → DNAGenome) (fallback : DNAGenome)
    (L n : ℕ) (C : Finset DNAGenome)
    (z : Fin (n-2*(n/3)) → DNARead L)
    (hsound : ∀ x∈xs,∀ q,score x=some q →
      decode x∈C ∧ tupleLikelihood (circularReadPMF (decode x) L) (n-2*(n/3)) z≠0 ∧
      q=intScore L n (decode x) z)
    (hcomplete : ∀ T∈C, tupleLikelihood (circularReadPMF T L) (n-2*(n/3)) z≠0 →
      ∃ x∈xs,score x=some (intScore L n T z))
    (T : DNAGenome) (hT : T∈C)
    (hpos : tupleLikelihood (circularReadPMF T L) (n-2*(n/3)) z≠0) :
    let D := decodeSelected xs score decode fallback
    D∈C ∧ tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0 ∧
      intScore L n T z≤ intScore L n D z := by
  obtain ⟨x,hx,hq⟩ := hcomplete T hT hpos
  have hv := scan_valid score xs
  unfold decodeSelected
  cases he : scan score xs with
  | none =>
    rw [he] at hv
    have hz := hv x hx
    rw [hq] at hz
    contradiction
  | some p =>
    obtain ⟨y,k⟩ := p
    rw [he] at hv
    obtain ⟨hy,hk,hm⟩ := hv
    obtain ⟨hd,hp,heq⟩ := hsound y hy k hk
    exact ⟨hd,hp,heq ▸ hm x hx (intScore L n T z) hq⟩

/-- Soundness/completeness of the encoding-level score suffices for the
arbitrary-selection statistical theorem. No explicit word is needed
during the fold. -/
theorem encoded_rule_valid (L n : ℕ) (ha : 0< n/3)
    (near large : Generator L (n/3) (n/3))
    (R : RepFamily L)
    (xs : Block L (n/3) → Block L (n/3) → List X)
    (decode : Block L (n/3) → Block L (n/3) → X → DNAGenome)
    (scoreOpt : Block L (n/3) → Block L (n/3) →
      Block L (n-2*(n/3)) → X → Option ℤ)
    (fallback : DNAGenome)
    (hsound : ∀ x y z e,e∈xs x y → ∀ q,scoreOpt x y z e=some q →
      decode x y e∈retain L R (fun w => freq w (n/3) y) (x ⟨0,ha⟩) (near x y∪large x y) ∧
      tupleLikelihood (circularReadPMF (decode x y e) L) (n-2*(n/3)) z≠0 ∧
      q=intScore L n (decode x y e) z)
    (hcomplete : ∀ x y z T,T∈retain L R (fun w => freq w (n/3) y)
      (x ⟨0,ha⟩) (near x y∪large x y) →
      tupleLikelihood (circularReadPMF T L) (n-2*(n/3)) z≠0 →
      ∃ e∈xs x y,scoreOpt x y z e=some (intScore L n T z)) :
    RuleValid L (n/3) (n/3) (n-2*(n/3)) ha near large R (provider L n)
      (fun x y z => decodeSelected (xs x y) (scoreOpt x y z) (decode x y) fallback) := by
  intro x y T hT z hp
  obtain ⟨hm,hp',hs⟩ := decodeSelected_valid (xs x y) (scoreOpt x y z)
    (decode x y) fallback L n _ z (hsound x y z) (hcomplete x y z) T hT hp
  refine ⟨hm,hp',?_⟩
  unfold provider
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (scaleInt (n+L)))
  exact_mod_cast hs

/-- Concrete selection from a list of fully scored descriptors. A decoder
for a validated large count vector is invoked once (or not at all). -/
def winner (xs : List X) (score : X → Option ℤ) : Option X :=
  (scan score xs).map Prod.fst

theorem winner_decode (xs : List X) (score : X → Option ℤ)
    (decode : X → DNAGenome) (fallback : DNAGenome) :
    (winner xs score |>.map decode).getD fallback =
      decodeSelected xs score decode fallback := by
  unfold winner decodeSelected
  cases scan score xs <;> rfl

#print axioms decodeSelected_valid
#print axioms encoded_rule_valid
#print axioms winner_decode
end AssemblyP1.CleanEncodedSelection
