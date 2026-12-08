import AssemblyP1.CleanBinaryInput
import AssemblyP1.CleanNearIndex
import AssemblyP1.CleanRealizableGuard
import AssemblyP1.CleanWeightedRealizer
import AssemblyP1.CleanMinRotation
import AssemblyP1.CleanGraphAssignmentProof
import AssemblyP1.CleanSuffixRedirectMembership

/-! The concrete clean estimator. Every primitive correctness obligation
is discharged for the actual implementation; the generic composition
theorems retain their explicit contracts for reuse. -/
set_option autoImplicit false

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

/-- A concrete least circular window, using the verified linear
minimum-rotation algorithm on the indexed candidate. -/
def minStart : MinStart := fun _ D =>
  ⟨CleanMinRotation.boothMin D.sym D.len_pos,
    CleanMinRotation.booth_lt D.sym D.len_pos⟩

theorem minStart_valid : MinValid minStart := by
  intro L D _ hLG r
  exact CleanMinRotation.booth_genome_least hLG r

/-- The actual weighted stack traversal satisfies its former contract. -/
theorem run_valid : RunValid := by
  intro m E g hE hpos hbal hconn
  unfold denseTour
  exact CleanStackEuler.run_checkTour g hbal Finset.univ
    (fun e => ⟨fun _ => hpos e, fun _ => Finset.mem_univ e⟩)
    hconn ⟨0,hE⟩ (hpos ⟨0,hE⟩)

/-- No minimum-rotation or Euler-realization oracle remains. -/
def concreteIndexed (prep : GraphPrep) (L n : ℕ)
    (bs : List Bool) (r : Fin n → DNARead L) : DNAGenome :=
  concrete minStart prep L n bs r

open scoped Classical in
theorem competitiveIndexed (prep : GraphPrep)
    (hsem : SuffixValid) (hp : RealizablePrepValid prep)
    (B L m n : ℕ) (δ : ℝ) (bs : List Bool) (hbits : bitsVal bs=exponent δ)
    (hL : 2≤ L) (hLB : L≤ B) (hδ0 : 0<δ) (hδ : δ≤ 1/8)
    (hm : Feasible B L m δ) (hn : 10000000000*m≤ n) :
    ∀ S,InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (concreteIndexed prep L n bs r) S)≤δ :=
  competitive minStart prep minStart_valid hsem hp run_valid
    B L m n δ bs hbits hL hLB hδ0 hδ hm hn

/-- The complete executable graph preprocessor, with no representative
or histogram oracle. -/
def graphPrep : GraphPrep :=
  CleanGraphPayload.payloadPrep CleanGraphAssignment.assignment

theorem graphPrep_valid : RealizablePrepValid graphPrep :=
  CleanGraphPayload.payloadPrep_valid _ (CleanGraphAssignment.assignment_valid
    CleanGraphAssignmentProof.coverage)

/-- Fully concrete clean estimator. No primitive correctness oracle remains. -/
def concreteClean (L n : ℕ) (bs : List Bool) (r : Fin n → DNARead L) : DNAGenome :=
  concreteIndexed graphPrep L n bs r

open scoped Classical in
theorem competitiveClean
    (B L m n : ℕ) (δ : ℝ) (bs : List Bool) (hbits : bitsVal bs=exponent δ)
    (hL : 2≤ L) (hLB : L≤ B) (hδ0 : 0<δ) (hδ : δ≤ 1/8)
    (hm : Feasible B L m δ) (hn : 10000000000*m≤ n) :
    ∀ S,InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (concreteClean L n bs r) S)≤δ :=
  competitiveIndexed graphPrep CleanSuffixRedirectMembership.suffixValid graphPrep_valid
    B L m n δ bs hbits hL hLB hδ0 hδ hm hn

#print axioms graphPrep_valid
#print axioms competitiveClean
#print axioms minStart_valid
#print axioms run_valid
#print axioms competitiveIndexed
#print axioms competitive
end AssemblyP1.CleanConcreteComposition
