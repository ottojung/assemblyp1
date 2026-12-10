import AssemblyP1.CleanRAMNearCandidatePrep
import AssemblyP1.CleanRAMNearDriver

/-! A complete candidate call: raw candidate DNA to the persistent
source-score winner, with the placement registers restored. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearCallFrame
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMNearCandidateInit CleanRAMNearCandidateReturn
open CleanRAMNearCandidateData CleanRAMNearIndexLayout CleanRAMNearPrepare CleanRAMNearRegion
open CleanRAMNearCandidatePrep CleanRAMNearPreparedCandidate
open CleanRAMStreamRows CleanRAMLocalItemsSource
open CleanRAMSparseAccum (LogMem)
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open CleanRAMNearWinner CleanRAMSelection
open CleanNearIndex CleanNearLengthScan CleanConcreteComposition CleanDictionaryMatcher
open CleanFixedTrie CleanReadDictionary CleanCappedScore CleanCandidateLocalScore CleanNearRuntime
open ResearchQuestions
variable {w : ℕ}

def CallFrame (s t : State w) (base L : ℕ) : Prop :=
  ∀ x,Outside x (header base) 18 →
    Outside x (winnerBase base L) (workEnd base L-winnerBase base L) → t.mem x=s.mem x

theorem score_frame (s t : State w) (base L G K R : ℕ)
    (hh : G≤2*L) (hk : K≤5*L) (hr : R≤2*L)
    (hf : ∀ x,Outside x (itemBase base L) (5*G) →
      Outside x (cellBase base L) (5*K) →
      Outside x (pairsBase base L) (2*K) →
      Outside x (repsBase base L) (2*R) →
      Outside x (spillBase base L) 9 →
      Outside x (winnerBase base L) (2*L) → t.mem x=s.mem x) :
    ∀ x,Outside x (winnerBase base L) (prepEnd base L-winnerBase base L) → t.mem x=s.mem x := by
  intro x hx
  unfold Outside winnerBase prepEnd repIDBase cellBase itemBase endAddr spillBase at hx
  apply hf <;>
    simp only [Outside,winnerBase,repsBase,pairsBase,cellBase,itemBase,endAddr,spillBase] <;> omega


theorem combine (s v q u : State w) (base L : ℕ)
    (_hb : 32≤base) (hL : 2≤L) (hf : workEnd base L<2^w)
    (hp : Frame s v base L)
    (hs : ∀ x,Outside x (winnerBase base L) (prepEnd base L-winnerBase base L) →
      q.mem x=v.mem x)
    (hm : u.mem=q.mem) : CallFrame s u base L := by
  have hwin : winnerBase base L=base+2*L := rfl
  have hsp : spillBase base L=base+20*L := rfl
  obtain ⟨hrep,hidx,hstream,hend⟩ := range_values base L
  have hprep : prepEnd base L=indexBase base L := rfl
  intro p hh hw
  have hwo : p.val < winnerBase base L ∨ workEnd base L≤p.val := by
    unfold Outside at hw
    omega
  rw [hm,hs _ (by unfold Outside; omega),hp _ hh (by unfold Outside; omega)]
  intro he
  have he' := congrArg Fin.val he
  rw [encode_exact _ _ (by omega)] at he'
  omega

#print axioms combine
end AssemblyP1.CleanRAMNearCallFrame
