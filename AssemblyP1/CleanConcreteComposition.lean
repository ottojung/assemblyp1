import AssemblyP1.CleanBinaryInput
import AssemblyP1.CleanNearIndex
import AssemblyP1.CleanRealizableGuard
import AssemblyP1.CleanWeightedRealizer

/-! The concrete clean estimator, with only the residual primitive
obligations exposed. In particular the graph guard and the weighted
spelling are no longer abstract estimator parameters. -/
namespace AssemblyP1.CleanConcreteComposition
open SourceFaithfulIs ResearchQuestions CleanMainComposition CleanNearIndex
open CleanRealizableGuard CleanWeightedRealizer CleanDenseSpelling
open CleanBinaryInput CleanLinearRuntime CleanMinimaxDefinition
open FiniteReadRecovery FiniteReadRecoveryGenome CleanBoundaryL

def concrete (start : MinStart) (prep : GraphPrep) (L n : ℕ)
    (bs : List Bool) (r : Fin n → DNARead L) : DNAGenome :=
  completeBits (main (indexer start) (guarded prep) realize) L n bs r

open scoped Classical in
theorem competitive (start : MinStart) (prep : GraphPrep)
    (hs : MinValid start) (hsem : SuffixValid)
    (hp : RealizablePrepValid prep) (hr : RunValid)
    (B L m n : ℕ) (δ : ℝ) (bs : List Bool) (hbits : bitsVal bs=exponent δ)
    (hL : 2≤ L) (hLB : L≤ B) (hδ0 : 0<δ) (hδ : δ≤ 1/8)
    (hm : Feasible B L m δ) (hn : 10000000000*m≤ n) :
    ∀ S,InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (concrete start prep L n bs r) S)≤δ :=
  competitive_composed _ _ _ (near_indexer_contract start hs hsem)
    (guarded_valid prep hp) (realizer_valid hr)
    B L m n δ bs hbits hL hLB hδ0 hδ hm hn

#print axioms competitive
end AssemblyP1.CleanConcreteComposition
