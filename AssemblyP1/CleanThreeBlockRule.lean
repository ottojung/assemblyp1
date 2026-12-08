import AssemblyP1.CleanSelectionRule
import AssemblyP1.CleanEstimatorComposition
import AssemblyP1.CleanTripleSplit
import AssemblyP1.CleanCoverageBudget

/-! The estimator's three-block composition. The raw near/large generators
are explicit parameters until the generator and structural obligations
are discharged. The filtering and selection are the actual definitions. -/
namespace AssemblyP1.CleanThreeBlockRule
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanGenomeFilter GenomeSpectrumFibre CleanGenomeSelection CleanPenaltyScore
open CleanCandidateFilter CleanArgmax CleanRetainedSelection CleanTripleSplit
open EmpiricalDivergence CleanConfidenceBudget CleanTrainingBudget
open scoped Classical BigOperators

open CleanEstimatorComposition CleanSelectionRule

abbrev Rule (L a b c : ℕ) := Block L a → Block L b → Block L c → DNAGenome

def RuleValid (L a b c : ℕ) (ha : 0<a)
    (near large : Generator L a b) (R : RepFamily L)
    (approx : Score L a b c) (A : Rule L a b c) : Prop :=
  ∀ x y T, T∈retain L R (fun w => freq w b y) (x ⟨0,ha⟩) (near x y∪large x y) →
  ∀ z,tupleLikelihood (circularReadPMF T L) c z≠0 →
    A x y z∈retain L R (fun w => freq w b y) (x ⟨0,ha⟩) (near x y∪large x y) ∧
    tupleLikelihood (circularReadPMF (A x y z) L) c z≠0 ∧
    approx x y T z≤approx x y (A x y z) z

theorem three_block_confidence_rule (S : DNAGenome) (L a b c : ℕ) (ha : 0<a)
    (hL : 2≤L) (hLG : L<S.len) (hprim : S.IsPrimitive)
    (hfibre : spectrumFibreCard S L=1)
    (hcard : L+1≤(supportEdges S L).card)
    (R : RepFamily L) (rep : RepMap L)
    (hR : R (supportEdges S L)⊆supportEdges S L)
    (hunit : ∃ w∈R (supportEdges S L),readCount S L w=1)
    (hrep : ∀ D : DNAGenome,∀ w∈supportEdges D L,
      rep (supportEdges D L) w∈R (supportEdges D L) ∧
      readCount D L w=readCount D L (rep (supportEdges D L) w))
    (near large : Generator L a b)
    (G1 : Block L a → Prop) (G2 : Block L b → Prop)
    (hgood : ∀ x y,G1 x→G2 y→
      Accurate S L (R (supportEdges S L)) (fun w => freq w b y) →
      tupleLikelihood (circularReadPMF S L) a x≠0 →
      (∃ T∈near x y∪large x y,IsRotation T S) ∧
      (∀ D∈near x y,D.len≤2*S.len) ∧
      (∀ D∈large x y,supportEdges D L=supportEdges S L))
    (t : ℝ) (ht : 1≤t) (hc : 10000*scale S.len L*t≤c)
    (hb : 1620000*scale S.len L*t≤b)
    (hbudget : ∑ w∈R (supportEdges S L),readCount S L w≤9*(S.len-L))
    (b1 b2 : ℝ)
    (h1 : eventProb (circularReadPMF S L) a (fun x => ¬G1 x)≤b1)
    (h2 : eventProb (circularReadPMF S L) b (fun y => ¬G2 y)≤b2)
    (approx : Score L a b c) (Aselect : Rule L a b c)
    (hselect : RuleValid L a b c ha near large R approx Aselect)
    (happrox : ∀ x y,∀ D∈retain L R (fun w => freq w b y)
      (x ⟨0,ha⟩) (near x y∪large x y),∀ z,
      tupleLikelihood (circularReadPMF D L) c z≠0 →
      |approx x y D z-score (circularReadPMF D L) c z D.len|≤1/8) :
    eventProb (circularReadPMF S L) (a+(b+c))
      (fun r => ¬IsRotation (Aselect
        (block1 r) (block2 r) (block3 r)) S)≤b1+b2+3*Real.exp (-t) := by
  classical
  let p := circularReadPMF S L
  let A : Block L b → Prop := fun y => Accurate S L (R (supportEdges S L)) (fun w => freq w b y)
  let P1 : Block L a → Prop := fun x => G1 x ∧ tupleLikelihood p a x≠0
  let P2 : Block L b → Prop := fun y => G2 y ∧ A y
  have hp := circularReadPMF_isPmf S L
  have hA := rep_accuracy_budget S L b (by omega) hLG (R (supportEdges S L)) hR hbudget t ht hb
  have hP1 := (require_nonzero p hp a G1).trans h1
  have hP2 : eventProb p b (fun y => ¬P2 y)≤b2+Real.exp (-t) := by
    have h := DirectSpectrumRecovery.eventProb_or_le p hp b (fun y => ¬G2 y) (fun y => ¬A y)
    have h2' : @eventProb (DNARead L) _ p b (fun y => ¬G2 y)
        (fun y => Classical.propDecidable (¬G2 y))≤b2 := by
      convert h2 using 1 <;> apply event_dec_eq
    have hA' : @eventProb (DNARead L) _ p b (fun y => ¬A y)
        (fun y => Classical.propDecidable (¬A y))≤Real.exp (-t) := by
      convert hA using 1 <;> apply event_dec_eq
    refine le_trans ?_ (h.trans (add_le_add h2' hA'))
    unfold eventProb
    apply Finset.sum_le_sum
    intro y _
    by_cases he : ¬P2 y
    · have he' : ¬G2 y ∨ ¬A y := by simpa only [P2,not_and_or] using he
      rw [ite_eq_left he,ite_eq_left he']
    · rw [ite_eq_right he]
      split_ifs
      · exact tupleLikelihood_nonneg p b y hp.1
      · rfl
  have hsel (x : Block L a) (y : Block L b) (hx : P1 x) (hy : P2 y) :
      eventProb p c (fun z => ¬IsRotation (Aselect x y z) S)
      ≤2*Real.exp (-t) := by
    obtain ⟨⟨T,hT,hrot⟩,hnear,hlarge⟩ := hgood x y hx.1 hy.1 hy.2 hx.2
    have hu := (pmf_pos_iff_count S L (x ⟨0,ha⟩)).mp
      (positive_observations p hp a x hx.2 ⟨0,ha⟩)
    exact retained_confidence_rule S L c hL hLG hprim hfibre hcard
      (near x y) (large x y) (x ⟨0,ha⟩) hu T hT hrot hnear hlarge R rep
      (fun w => freq w b y) hR hunit hy.2 hrep t ht hc (approx x y) (Aselect x y) (hselect x y) (happrox x y)
  have h := triple_bound p hp a b c P1 P2
    (fun x y z => ¬IsRotation (Aselect x y z) S)
    (2*Real.exp (-t)) (by positivity) (by
      intro x y hx hy
      convert hsel x y hx hy using 1
      unfold eventProb
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> rfl)
  have hP1' : @eventProb (DNARead L) _ p a (fun x => ¬P1 x)
      (fun x => @instDecidableNot (P1 x) (Classical.propDecidable (P1 x)))≤b1 := by
    convert hP1 using 1 <;> apply event_dec_eq
  have hP2' : @eventProb (DNARead L) _ p b (fun y => ¬P2 y)
      (fun y => @instDecidableNot (P2 y) (Classical.propDecidable (P2 y)))≤b2+Real.exp (-t) := by
    convert hP2 using 1 <;> apply event_dec_eq
  have hout := h.trans (add_le_add_left (add_le_add hP1' hP2') (2*Real.exp (-t)))
  convert hout using 1
  · apply event_dec_eq
  · ring

#print axioms three_block_confidence_rule
end AssemblyP1.CleanThreeBlockRule
