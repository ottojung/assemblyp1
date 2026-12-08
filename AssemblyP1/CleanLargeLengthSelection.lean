import AssemblyP1.CleanLargeEvaluation
import AssemblyP1.CleanStreamSelection

/-! The large branch streams only lengths and scores. A valid length
is realized by an Euler word only after the winner is selected. -/
namespace AssemblyP1.CleanLargeLengthSelection
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open FiniteReadRecovery FiniteReadRecoveryGenome PopulationReduction
open CleanFixedTrie CleanObservedGraph CleanVertexIndex CleanIndexedEuler
open CleanObservedIndex CleanGraphBalance CleanLargeCountVector
open CleanIntegerArithmetic CleanIntegerFilter CleanCandidateFilter CleanLargeGenerator
open CleanHistogramScore CleanCertifiedScore CleanLogPrecision
open CleanAllLengthsStructure CleanLargeScore CleanLargeEvaluation CleanGenomeFilter
open CleanStreamSelection

def lengthScore (L K n : ℕ) (es : List (Arc L K))
    (observed : Arc L K → ℕ) (isRep : Arc L K → Bool)
    (logs : ℕ → ℕ) (h : ℕ) : Option ℤ :=
  (evaluateLength L K n h es observed isRep logs).map Prod.snd

def bestLength (L K n hmax : ℕ) (es : List (Arc L K))
    (observed : Arc L K → ℕ) (isRep : Arc L K → Bool)
    (logs : ℕ → ℕ) : Option (ℕ × ℤ) :=
  scan (lengthScore L K n es observed isRep logs) (List.range (hmax+1))

theorem bestLength_valid (L K n hmax : ℕ) (es : List (Arc L K))
    (observed : Arc L K → ℕ) (isRep : Arc L K → Bool) (logs : ℕ → ℕ) :
    Valid (lengthScore L K n es observed isRep logs) (List.range (hmax+1))
      (bestLength L K n hmax es observed isRep logs) :=
  scan_valid _ _


open scoped Classical in
theorem score_realization (L n h : ℕ) (hL : 2≤L) (hn : 0<n/3)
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
    lengthScore L (vertexDictionary (source x y z)).next n
      (arcList (source x y z)) observed isRep (logTable (n+L)) h =
    if keep L R (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ))
          (x ⟨0,hn⟩) D ∧
        tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
    then some (intScore L n D z)
    else none := by
  classical
  unfold lengthScore
  rw [eval_spec L n h hL hn x y z R rep observed isRep D hlen hE hR hRep hobs hcounts]
  split_ifs <;> rfl

#print axioms bestLength_valid
#print axioms score_realization
end AssemblyP1.CleanLargeLengthSelection
