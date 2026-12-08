import AssemblyP1.CleanLargeScore
import AssemblyP1.CleanCandidateKeyTransfer

/-! Evaluate a large length using the shared graph, a representative
observation array, and the shared log table. The returned descriptor
contains the validated count vector and integer score, not an Euler word. -/
namespace AssemblyP1.CleanLargeEvaluation
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open FiniteReadRecovery FiniteReadRecoveryGenome PopulationReduction
open CleanFixedTrie CleanObservedGraph CleanVertexIndex CleanIndexedEuler
open CleanObservedIndex CleanGraphBalance CleanLargeCountVector
open CleanIntegerArithmetic CleanIntegerFilter CleanCandidateFilter CleanLargeGenerator
open CleanReadDictionary CleanCircularMatcher CleanTrieHistogram CleanLocalFilter
open CleanHistogramScore CleanSparseCoverageScore CleanCertifiedScore CleanLogPrecision
open CleanAllLengthsStructure CleanLargeScore CleanGenomeFilter

variable {L K : ℕ}

def evaluateLength (L K n h : ℕ) (es : List (Arc L K))
    (observed : Arc L K → ℕ) (isRep : Arc L K → Bool)
    (logs : ℕ → ℕ) : Option (Weighted L K × ℤ) :=
  let xs := vector (n/3) h es observed
  if validate L h K xs && decide (L≤ h) &&
      passesPairs (n/3) h (repPairs isRep xs) then
    (sparseScore logs (n-2*(n/3)) h (holdoutPairs xs)).map (fun s => (xs,s))
  else none

theorem eval_valid {L K n h : ℕ} (es : List (Arc L K))
    (observed : Arc L K → ℕ) (isRep : Arc L K → Bool) (logs : ℕ → ℕ)
    (xs : Weighted L K) (s : ℤ)
    (he : evaluateLength L K n h es observed isRep logs=some (xs,s)) :
    xs=vector (n/3) h es observed ∧ validate L h K xs=true ∧
      L≤ h ∧ passesPairs (n/3) h (repPairs isRep xs)=true ∧
      sparseScore logs (n-2*(n/3)) h (holdoutPairs xs)=some s := by
  unfold evaluateLength at he
  dsimp only at he
  split at he
  · rename_i hg
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hg
    cases hs : sparseScore logs (n-2*(n/3)) h
      (holdoutPairs (vector (n/3) h es observed)) with
    | none => simp [hs] at he
    | some q =>
      simp [hs,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨rfl,hg.1.1,hg.1.2,hg.2,hs⟩
  · simp at he

open scoped Classical in
/-- For every realization of the rounded vector, the actual evaluator
agrees with the exact retained-candidate scoring rule. -/
theorem eval_spec (L n h : ℕ) (hL : 2≤ L) (hn : 0 < n/3)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (R : RepFamily L) (rep : RepMap L)
    (observed : Arc L (vertexDictionary (source x y z)).next → ℕ)
    (isRep : Arc L (vertexDictionary (source x y z)).next → Bool)
    (D : DNAGenome) (hlen : D.len=h)
    (hE : ((source x y z).map Prod.fst).toFinset=supportEdges D L)
    (hR : R (supportEdges D L)⊆supportEdges D L)
    (hRep : ∀ e∈arcList (source x y z),isRep e=true ↔ e.word∈R (supportEdges D L))
    (hobs : ∀ e∈arcList (source x y z),observed e=
      CleanHistogramScore.multiplicity y (rep (supportEdges D L) e.word))
    (hcounts : readCount D L=counts L h (supportEdges D L) rep
      (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ))) :
    evaluateLength L (vertexDictionary (source x y z)).next n h
      (arcList (source x y z)) observed isRep (logTable (n+L)) =
    if keep L R (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ))
          (x ⟨0,hn⟩) D ∧
        tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
    then some (vector (n/3) h (arcList (source x y z)) observed,intScore L n D z)
    else none := by
  classical
  let es := source x y z
  let weight := fun e : Arc L (vertexDictionary es).next => roundDiv (h*observed e) (n/3)
  have hw : ∀ e∈arcList es,weight e=readCount D L e.word := by
    intro e he
    dsimp [weight]
    rw [hcounts,←hE]
    exact count_weight es h (n/3) hn rep (CleanHistogramScore.multiplicity y) observed
      (by intro e he; rw [hE]; exact hobs e he) e he
  have hv : validate L h (vertexDictionary es).next (vector (n/3) h (arcList es) observed)=true := by
    unfold vector
    apply (validate_iff es h (source_nodup x y z) (readCount D L) weight hw
      (by
        intro w hw
        rw [hE] at hw
        have hh := (mem_supportEdges D L w).not.mp hw
        omega)).mpr
    rw [hE,←hlen]
    exact (validIndexed_iff _ _).mpr (valid_true D L hL) |>.1
  have hf := large_filter x y z weight D (R (supportEdges D L)) hE hw hR isRep hRep
  have hs := large_score L n x y z weight D hE hw
  have ha : 0 < readCount D L (x ⟨0,hn⟩) := by
    apply (mem_supportEdges D L _).mp
    rw [←hE,source,sample_edges_finset]
    exact Finset.mem_image.mpr ⟨⟨0,hn⟩,Finset.mem_univ _,rfl⟩
  unfold evaluateLength
  dsimp only
  change (if validate L h _ (vector (n/3) h (arcList es) observed) &&
        decide (L≤ h) && passesPairs (n/3) h (repPairs isRep (vector (n/3) h (arcList es) observed))
      then (sparseScore _ _ h (holdoutPairs (vector (n/3) h (arcList es) observed))).map _
      else none)=_
  rw [hv,Bool.true_and]
  have hf' : passesPairs (n/3) h (repPairs isRep (vector (n/3) h (arcList es) observed))=true ↔
      integerPasses L (n/3) D.len (R (supportEdges D L)) (readCount D L)
        (CleanHistogramScore.multiplicity y) := by
    rw [hlen] at hf
    rw [hlen]
    exact hf
  have hs' : sparseScore (logTable (n+L)) (n-2*(n/3)) h
        (holdoutPairs (vector (n/3) h (arcList es) observed)) =
      if tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
      then some (intScore L n D z) else none := by
    change sparseScore _ _ h (holdoutPairs ((arcList es).map (fun e => (e,weight e))))=_
    rw [hlen] at hs
    exact hs
  rw [hs']
  have hg : (decide (L≤ h) && passesPairs (n/3) h
      (repPairs isRep (vector (n/3) h (arcList es) observed)))=true ↔
      keep L R (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ))
        (x ⟨0,hn⟩) D := by
    rw [Bool.and_eq_true,decide_eq_true_eq,hf',←integerKeep_iff D L (n/3) hn R _ _,
      hlen]
    simp [ha]
  by_cases hk : keep L R (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ))
      (x ⟨0,hn⟩) D
  · rw [ite_eq_left (hg.mpr hk)]
    by_cases hl : tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0 <;> simp [hk,hl]
  · rw [ite_eq_right (fun he => hk (hg.mp he))]
    simp [hk]

#print axioms eval_valid
#print axioms eval_spec
end AssemblyP1.CleanLargeEvaluation
