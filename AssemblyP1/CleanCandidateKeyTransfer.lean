import AssemblyP1.CleanThreeBlockRule
import AssemblyP1.CleanGuardedComposition
import AssemblyP1.CleanCertifiedScore

/-! Realizations of a count vector need not equal the noncomputable chosen
Euler word. Equal length/law keys suffice for the statistical argument.
This also permits duplicate near placements and arbitrary streaming ties. -/
namespace AssemblyP1.CleanCandidateKeyTransfer
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open GenomeSpectrumFibre CleanCandidateKeys CleanCandidateFilter CleanGenomeFilter
open CleanCertifiedScore CleanEstimatorComposition CleanThreeBlockRule
open CleanGuardedComposition CleanLinearRuntime CleanGuardSuccess CleanGenomeSelection
open EmpiricalDivergence CleanConfidenceBudget CleanTripleSplit
open scoped Classical BigOperators

theorem key_len {L : ℕ} {D E : DNAGenome} (h : key L D=key L E) : D.len=E.len :=
  congrArg Prod.fst h

theorem key_law {L : ℕ} {D E : DNAGenome} (h : key L D=key L E) :
    circularReadPMF D L=circularReadPMF E L := congrArg Prod.snd h

theorem key_counts {L : ℕ} {D E : DNAGenome} (h : key L D=key L E) :
    readCount D L=readCount E L :=
  (KnownLengthIdentifiability.law_eq_iff_count_eq E D L (key_len h)).mp (key_law h)

theorem key_support {L : ℕ} {D E : DNAGenome} (h : key L D=key L E) :
    supportEdges D L=supportEdges E L := by
  ext w
  rw [mem_supportEdges,mem_supportEdges,key_counts h]

theorem key_truth {L : ℕ} {S D E : DNAGenome} (hf : spectrumFibreCard S L=1)
    (h : key L D=key L E) (hrot : IsRotation E S) : IsRotation D S := by
  apply (KnownLengthIdentifiability.fibre_one_iff S L).mp hf D
    ((key_len h).trans hrot.1)
  exact (key_counts h).trans (rotation_counts S E L hrot)

theorem key_keep (L : ℕ) (R : RepFamily L) (x : DNARead L → ℝ) (u : DNARead L)
    (D E : DNAGenome) (h : key L D=key L E) :
    keep L R x u D ↔ keep L R x u E := by
  unfold keep Passes
  rw [key_len h,key_counts h,key_support h,key_law h]

theorem key_score (L n : ℕ) (D E : DNAGenome) (h : key L D=key L E)
    (z : Fin (n-2*(n/3)) → DNARead L) : intScore L n D z=intScore L n E z := by
  unfold intScore
  rw [key_len h,key_counts h]

def SameKeys (L : ℕ) (A B : Finset DNAGenome) : Prop :=
  (∀ D∈A,∃ E∈B,key L D=key L E) ∧ (∀ E∈B,∃ D∈A,key L D=key L E)

theorem sameKeys_retain (L : ℕ) (A B : Finset DNAGenome) (h : SameKeys L A B)
    (R : RepFamily L) (x : DNARead L → ℝ) (u : DNARead L) :
    SameKeys L (retain L R x u A) (retain L R x u B) := by
  classical
  constructor
  · intro D hD
    obtain ⟨hd,hk⟩ := Finset.mem_filter.mp hD
    obtain ⟨E,he,heq⟩ := h.1 D hd
    exact ⟨E,Finset.mem_filter.mpr ⟨he,(key_keep L R x u D E heq).mp hk⟩,heq⟩
  · intro E hE
    obtain ⟨he,hk⟩ := Finset.mem_filter.mp hE
    obtain ⟨D,hd,heq⟩ := h.2 E he
    exact ⟨D,Finset.mem_filter.mpr ⟨hd,(key_keep L R x u D E heq).mpr hk⟩,heq⟩

theorem sameKeys_good (S : DNAGenome) (L : ℕ) (hf : spectrumFibreCard S L=1)
    (N M N' M' : Finset DNAGenome)
    (hN : SameKeys L N' N) (hM : SameKeys L M' M)
    (hgood : (∃ T∈N∪M,IsRotation T S) ∧
      (∀ D∈N,D.len≤2*S.len) ∧ (∀ D∈M,supportEdges D L=supportEdges S L)) :
    (∃ T∈N'∪M',IsRotation T S) ∧
      (∀ D∈N',D.len≤2*S.len) ∧ (∀ D∈M',supportEdges D L=supportEdges S L) := by
  classical
  obtain ⟨⟨T,hT,hr⟩,hn,hm⟩ := hgood
  refine ⟨?_,?_,?_⟩
  · rcases Finset.mem_union.mp hT with h|h
    · obtain ⟨D,hd,hk⟩ := hN.2 T h
      exact ⟨D,Finset.mem_union.mpr (Or.inl hd),key_truth hf hk hr⟩
    · obtain ⟨D,hd,hk⟩ := hM.2 T h
      exact ⟨D,Finset.mem_union.mpr (Or.inr hd),key_truth hf hk hr⟩
  · intro D hd
    obtain ⟨E,he,hk⟩ := hN.1 D hd
    rw [key_len hk]
    exact hn E he
  · intro D hd
    obtain ⟨E,he,hk⟩ := hM.1 D hd
    exact (key_support hk).trans (hm E he)

/-- The guarded statistical bound holds for any realizations of the same
keys, any order of candidates, and any valid maximizer on those candidates. -/
theorem guarded_key_rule_confidence (S : DNAGenome) (L n t : ℕ) (ha : 0<n/3)
    (hL : 2≤L) (hLG : L<S.len) (hprim : S.IsPrimitive)
    (hfibre : spectrumFibreCard S L=1)
    (hcard : L+1≤(supportEdges S L).card)
    (R : RepFamily L) (rep : RepMap L)
    (hR : R (supportEdges S L)⊆supportEdges S L)
    (hunit : ∃ w∈R (supportEdges S L),readCount S L w=1)
    (hrep : ∀ D : DNAGenome,∀ w∈supportEdges D L,
      rep (supportEdges D L) w∈R (supportEdges D L) ∧
      readCount D L w=readCount D L (rep (supportEdges D L) w))
    (hbudget : ∑ w∈R (supportEdges S L),readCount S L w≤9*(S.len-L))
    (ht : 1≤t) (hn : sampleK*scale S.len L*(t:ℝ)≤n)
    (near large : Generator L (n/3) (n/3))
    (hnear : ∀ x y,SameKeys L (near x y) (CleanNearGuarded.guarded L n t x))
    (hlarge : ∀ x y,SameKeys L (large x y) (CleanLargeGuarded.guarded L n t R rep x y))
    (approx : Score L (n/3) (n/3) (n-2*(n/3)))
    (A : Rule L (n/3) (n/3) (n-2*(n/3)))
    (hA : RuleValid L (n/3) (n/3) (n-2*(n/3)) ha near large R approx A)
    (happrox : ∀ x y,∀ D∈retain L R (fun w => freq w (n/3) y)
      (x ⟨0,ha⟩) (near x y∪large x y),∀ z,
      tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0 →
      |approx x y D z-CleanPenaltyScore.score (circularReadPMF D L) (n-2*(n/3)) z D.len|≤1/8) :
    eventProb (circularReadPMF S L) (n/3+(n/3+(n-2*(n/3))))
      (fun r => ¬IsRotation (A (block1 r) (block2 r) (block3 r)) S)≤5*Real.exp (-(t:ℝ)) := by
  classical
  obtain ⟨hb,hc⟩ := block_budget S.len L n t hL hLG ht hn
  have h1 := prefix_budget S L n t hL hLG ht hn
  have h2 : @eventProb (DNARead L) _ (circularReadPMF S L) (n/3)
      (fun _ => ¬True) (fun _ => @instDecidableNot True (Classical.propDecidable True))≤(0:ℝ) := by
    unfold eventProb
    simp
  have hh := three_block_confidence_rule S L (n/3) (n/3) (n-2*(n/3)) ha
    hL hLG hprim hfibre hcard R rep hR hunit hrep near large
    (GoodPrefix S L n t) (fun _ => True) (by
      intro x y hx _ hy hp
      exact sameKeys_good S L hfibre _ _ _ _ (hnear x y) (hlarge x y)
        (good_generators S L n t hL hLG hfibre ht hn R rep hR hunit (hrep S) x y hx hy hp))
    (t:ℝ) (by exact_mod_cast ht) (by nlinarith) (by nlinarith) hbudget
    (2*Real.exp (-(t:ℝ))) 0 h1 h2 approx A hA happrox
  convert hh using 1 <;> first | apply event_dec_eq | ring

#print axioms key_counts
#print axioms key_keep
#print axioms key_score
#print axioms sameKeys_good
#print axioms guarded_key_rule_confidence
end AssemblyP1.CleanCandidateKeyTransfer
