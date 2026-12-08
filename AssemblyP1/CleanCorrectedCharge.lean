import AssemblyP1.CleanChargedExecution
import AssemblyP1.CleanLogTableActualCost

/-! The corrected main-stage charge replaces the earlier log-table model
by its full arithmetic budget. Also charge extra length/total traversals
during final realization and logarithmic guard evaluation. This is a
source-level charge; the cost expressions are not evaluated by output. -/
set_option autoImplicit false
namespace AssemblyP1.CleanCorrectedCharge
open SourceFaithfulIs ResearchQuestions CleanPipelineRuntime
open CleanConcreteComposition CleanMainComposition CleanExplicitOutput
open CleanFixedTrie CleanReadDictionary CleanObservedIndex CleanObservedGraph
open CleanVertexIndex CleanLargeScore CleanRealizableGuard
open CleanNearRuntime CleanSharedLogScan CleanCappedScore CleanDictionaryMatcher
open CleanActualScanBounds CleanGuardSuccess CleanLinearRuntime
open CleanPrimitiveInvocation CleanTrieRuntime CleanACRotation
open CleanBinaryInput CleanFullEstimator CleanTripleSplit CleanWorkAccounting
open CleanEndToEndVisits CleanLogTableActualCost CleanChargedExecution

def mainCharge (L n t : ℕ) (x y : Fin (n/3) → DNARead L)
    (z : Fin (n-2*(n/3)) → DNARead L) : ℕ :=
  let d := build (sampleRecords x y z)
  let es := edges d x
  let arcs := arcList es
  let info := guarded graphPrep L _ arcs
  let cap := capForLarge n t arcs info.isRep info.accepted
  let logs := tableLookup n L (sharedCap L n t cap)
  dictionaryVisits x y z+graphVisits es+
    4*arcs.length+tableActualCostFull n L (sharedCap L n t cap)+
    nearVisits L n t x (fromDictionary d)+largeVisits n t arcs info+
    winnerVisits n t es info logs+26*(n+L+1)

theorem mainCharge_le (L n t : ℕ) (x y : Fin (n/3) → DNARead L)
    (z : Fin (n-2*(n/3)) → DNARead L) :
    mainCharge L n t x y z≤3*mainVisits L n t x y z := by
  let d := build (sampleRecords x y z)
  let es := edges d x
  let arcs := arcList es
  let info := guarded graphPrep L _ arcs
  let cap := capForLarge n t arcs info.isRep info.accepted
  have h := tableActualCostFull_le_three_work n L (sharedCap L n t cap)
  dsimp only [cap,info,arcs,es,d] at h
  unfold mainCharge mainVisits
  dsimp only
  change _ ≤ _
  omega

def totalCharge (L n : ℕ) (bs : List Bool) (r : Input n L) : ℕ :=
  let raw := readAt r
  let s := (decodeCapped n bs).1
  let rr := resize (splitLen_eq n) raw
  shortcutVisits L n raw+
    (if 0<n then (decodeCapped n bs).2 else 0)+
    (if MainGuard L n s then mainCharge L n (s+4) (block1 rr) (block2 rr) (block3 rr) else 0)+
    n*L+n+(output bs r).size+16

theorem totalCharge_le (L n : ℕ) (bs : List Bool) (r : Input n L) :
    totalCharge L n bs r≤3*totalVisits L n bs r := by
  unfold totalCharge totalVisits
  dsimp only
  split_ifs with hn hg
  all_goals try omega
  all_goals
    have h := mainCharge_le L n ((decodeCapped n bs).1+4)
      (block1 (resize (splitLen_eq n) (readAt r)))
      (block2 (resize (splitLen_eq n) (readAt r)))
      (block3 (resize (splitLen_eq n) (readAt r)))
    omega

theorem totalCharge_linear (L n : ℕ) (bs : List Bool) (r : Input n L)
    (hL : 2≤L) (hbs : bs=[] ∨ ∃ rest,bs=true::rest) :
    totalCharge L n bs r≤61488*(n*L+L) := by
  have h := totalCharge_le L n bs r
  have h' := totalVisits_le L n bs r hL hbs
  unfold workK at h'
  omega

#print axioms mainCharge_le
#print axioms totalCharge_le
#print axioms totalCharge_linear
end AssemblyP1.CleanCorrectedCharge
