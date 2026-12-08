import AssemblyP1.CleanTrieRuntime
import AssemblyP1.CleanNearRuntime
import AssemblyP1.CleanWinnerRuntime
import AssemblyP1.CleanConnectivityRuntime
import AssemblyP1.CleanGraphPrepWork
import AssemblyP1.CleanGraphAssignmentVisits

/-! Compose the individual visit bounds for the clean pipeline.
The accounting counts passes over actual data and includes branches
that reject input. Each visit has a fixed word-RAM operation cost
when it operates on bounded-size records and indexed arrays.
No statement about native Lean evaluation time is made. -/
set_option autoImplicit false
namespace AssemblyP1.CleanPipelineRuntime
open SourceFaithfulIs ResearchQuestions
open CleanFixedTrie CleanTrieHistogram CleanReadDictionary CleanTrieFlatten
open CleanObservedIndex CleanObservedGraph CleanVertexIndex
open CleanGraphPayload CleanGraphAssignment CleanGraphAssignmentVisits
open CleanMainComposition CleanConcreteComposition CleanRealizableGuard
open CleanTrieRuntime CleanPrimitiveInvocation CleanActualScanBounds
open CleanNearRuntime CleanSharedLogScan CleanCappedScore CleanLargeScore
open CleanLargeCountVector CleanLargeEvaluation CleanWeightedRealizer
open CleanWinnerRuntime CleanConnectivityRuntime CleanObservedConnectivity
open CleanLinearRuntime CleanGuardSuccess CleanExplicitOutput
open CleanDictionaryMatcher
variable {L K : ℕ}

/-- Count the original records, dictionary insertion, first-block lookup,
ID table initialization/scans, and anchor lookup. Include four vertex dictionary builds (the explicit size and the
arc-list constructor in each of main and prepared), all four record
materializations, and both arc-list lookup passes. -/
def dictionaryVisits {a b c : ℕ}
    (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) : ℕ :=
  let rs := sampleRecords x y z
  let d := build rs
  let es := edges d x
  4*rs.length*(L+1)+buildVisits rs+4*a*(L+1)+4*d.next+
    2*(L+1)+4*buildVisits (vertexRecords es)+20*es.length*(L+1)+
    matcherVisits d+8

set_option maxHeartbeats 1000000 in
theorem dictionaryVisits_le {a b c : ℕ}
    (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (hL : 2≤L) :
    dictionaryVisits x y z≤220*(a+b+c)*L+4*L+14 := by
  let d := build (sampleRecords x y z)
  let es := edges d x
  have he : es.length≤a+b+c := source_edges_le x y z
  have hd : d.next≤a+b+c := by
    have h := build_next_le (sampleRecords x y z)
    rwa [sampleRecords_length] at h
  have hm := matcherVisits_le d
  have hn : nodeCount d.root≤(a+b+c)*(L+1) := dictNodes_le x y z
  have hv := vertexBuild_le es (a+b+c) he (by omega)
  unfold dictionaryVisits
  dsimp only
  rw [sampleRecords_length,dictBuild_visits]
  change 4*(a+b+c)*(L+1)+2*(a+b+c)*(L+1)+4*a*(L+1)+
    4*d.next+2*(L+1)+4*buildVisits (vertexRecords es)+
    20*es.length*(L+1)+matcherVisits d+8≤_
  have h1 := Nat.mul_le_mul_right (L+1) he
  have h2 : a≤a+b+c := by omega
  have h3 := Nat.mul_le_mul_right (L+1) h2
  have h4 : 2*(a+b+c)≤(a+b+c)*L := by nlinarith
  nlinarith

/-- Graph assignment visits, including a possible lexicographic fallback.
Charge all table sweeps, allocation, capacity scan, payload-record
materialization and collection. The two compared read words in each
fallback iteration are materialized, so charge three length-L passes.
Every representative-chain invocation is counted by the recursive
foldVisits, even if it performs no write. -/
def assignmentVisits (arcs : Array (Arc L K)) : ℕ :=
  let t := sharedTables arcs
  5*K+24*arcs.size+capacity arcs+3*arcs.size*L+4+
    foldVisits arcs t.succ t.seed (List.finRange arcs.size)
      (Array.replicate arcs.size none,0)

theorem assignmentVisits_le (arcs : Array (Arc L K)) :
    assignmentVisits arcs≤5*K+27*arcs.size+capacity arcs+
      3*arcs.size*L+4 := by
  unfold assignmentVisits
  dsimp only
  have h := assignment_visits_le arcs (sharedTables arcs).succ (sharedTables arcs).seed
  omega

/-- All graph preparation is charged, even if the support guard rejects. -/
def graphVisits (es : List (DNARead L × Entry)) : ℕ :=
  strongVisits (fun i : Fin (arcArray es).size => (atArc es i).tail)
    (fun i : Fin (arcArray es).size => (atArc es i).head)+
    assignmentVisits (arcArray es)

theorem graphVisits_le {a b c : ℕ}
    (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (hL : 2≤L) :
    graphVisits (source x y z)≤200*(a+b+c)*L+39 := by
  let es := source x y z
  have he : es.length≤a+b+c := source_edges_le x y z
  have hk := vertex_count_bound es
  have ha : (arcArray es).size=es.length := by simp [arcArray,arcList_length]
  have hcap : capacity (arcArray es)≤a+b+c := source_capacity_le x y z
  have hs := sourceStrongVisits_le es (source_nodup x y z) (by omega)
  have hv := assignmentVisits_le (arcArray es)
  unfold graphVisits
  change _+assignmentVisits (arcArray es)≤_

  have h1 := Nat.mul_le_mul_right L he
  have h2 : 2*(a+b+c)≤(a+b+c)*L := by nlinarith
  nlinarith

/-- Exact optional-cap scan; no scan is charged on a failed guard.
The per-height budget includes zero and the final height. -/
def largeVisits (n t : ℕ) (es : List (Arc L K))
    (info : LargeInfo L K) : ℕ :=
  match capForLarge n t es info.isRep info.accepted with
  | none => 0
  | some h => bestLengthWork h es.length K

theorem largeVisits_le (n t : ℕ) (es : List (Arc L K))
    (info : LargeInfo L K) (hL : 2≤L) (hn : L≤n)
    (hE : es.length≤n) (hK : K≤2*es.length) :
    largeVisits n t es info≤(24*workK+128)*(n*L) := by
  unfold largeVisits
  cases hh : capForLarge n t es info.isRep info.accepted with
  | none => simp
  | some h =>
    obtain ⟨hc,hg⟩ := cap_some n t es info.isRep info.accepted h hh
    exact largeGuard_scan_le h es.length K n L workK hg hK hE hc hL hn

/-- Charge a possible large winner, even if the near winner is selected. -/
def winnerVisits (n t : ℕ) (es : List (DNARead L × Entry))
    (info : LargeInfo L (vertexDictionary es).next) (logs : ℕ → ℕ) : ℕ :=
  let arcs := arcList es
  let cap := capForLarge n t arcs info.isRep info.accepted
  match runPrepared L _ n arcs info.observed info.isRep cap logs with
  | none => 1
  | some (h,_) => arcs.length+
      realizeVisits (vector (n/3) h arcs info.observed)+1

theorem winnerVisits_le (n t : ℕ) (es : List (DNARead L × Entry))
    (info : LargeInfo L (vertexDictionary es).next) (logs : ℕ → ℕ)
    (hL : 2≤L) (hE : es.length≤n) (hn : (es.map Prod.fst).Nodup) :
    winnerVisits n t es info logs≤65*n+21 := by
  unfold winnerVisits
  dsimp only
  cases hh : runPrepared L (vertexDictionary es).next n (arcList es) info.observed
    info.isRep (capForLarge n t (arcList es) info.isRep info.accepted) logs with
  | none => simp
  | some p =>
    rcases p with ⟨h,s⟩
    obtain ⟨hcap,ht⟩ := large_winner_len_total L _ n t (arcList es) info logs h s hh
    let w := fun e : Arc L (vertexDictionary es).next =>
      CleanIntegerArithmetic.roundDiv (h*info.observed e) (n/3)
    have hv := realizeVisits_le es w hn (by omega)
    change realizeVisits (vector (n/3) h (arcList es) info.observed)≤
      (vertexDictionary es).next+18*(vector (n/3) h (arcList es) info.observed).length+
      44*CleanLargeCountVector.total (vector (n/3) h (arcList es) info.observed)+20 at hv
    rw [vector_length,arcList_length,ht] at hv
    have hk := vertex_count_bound es
    simp only
    rw [arcList_length]
    omega

#print axioms dictionaryVisits_le
#print axioms graphVisits_le
#print axioms largeVisits_le
#print axioms winnerVisits_le
end AssemblyP1.CleanPipelineRuntime
