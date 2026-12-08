import AssemblyP1.CleanSuffixRuntime
import AssemblyP1.CleanConcreteComposition

/-! Concrete near-candidate pass accounting. We count all actual
enumerated placements, including rejected placements, and charge every
candidate even when its anchor or representative test fails.
Bounds are visits to fixed-size operations under the word-RAM model,
not arbitrary Lean heap execution times. -/
set_option autoImplicit false
namespace AssemblyP1.CleanNearRuntime
open SourceFaithfulIs ResearchQuestions CleanNearLengthScan CleanNearIndex
open CleanNearEvaluation CleanCandidateLocalScore CleanLocalFilter
open CleanCandidateHistogram CleanCircularMatcher CleanDictionaryMatcher
open CleanSuffixRuntime CleanLocalWorkBounds CleanMinRotation
open CleanLinearRuntime CleanWorkAccounting CleanActualScanBounds
open CleanConcreteComposition CleanACStream

theorem items_length (D : DNAGenome) (L K : ℕ)
    (ids : Fin D.len → Fin K) (m : Matcher) (hL : 0<L) :
    (items D L K ids m).length=D.len := by
  simp [items,List.length_zip,reportCircular_length _ _ _ hL]

theorem localCells_size (D : DNAGenome) (L K : ℕ)
    (ids : Fin D.len → Fin K) (m : Matcher) :
    (localCells D L K ids m).size=K := by
  simp [localCells]

theorem reps_length (cells : Array Cell) (is : List ℕ) :
    (representativePairs cells is).length=is.length := by
  simp [representativePairs]

theorem pairs_length (K : ℕ) (cells : Array Cell) :
    (pairs K cells).length=K := by
  simp [pairs]

/-- Per circular reporting pass: materialize the text, scan its symbols
and drop the initial reports. Every visited symbol is charged even if
the consumer short-circuits. -/
def reportWork (D : DNAGenome) (L : ℕ) : ℕ :=
  2*(circularText D L).length+scanVisits (circularText D L)

theorem reportWork_le (D : DNAGenome) (L : ℕ) (hL : L≤D.len) :
    reportWork D L≤8*D.len := by
  unfold reportWork scanVisits
  have h := circular_scan_bound D L hL
  omega

/-- Count actual pass lengths in evaluate. Both circular reports are
charged: anchor check and local histogram. The latter is charged even
if the first rejects. The ID list, zip, and aggregate fold each visit
at most one element per occurrence. Two passes over representatives
implement minimum and universal tests, after their construction.
The score list is built and folded once. -/
def scoreVisits (D : DNAGenome) (L : ℕ) (I : LocalIndex D)
    (m : Matcher) : ℕ :=
  let cs := localCells D L I.capacity I.ids m
  2*reportWork D L+(reportCircular m D L).length+
    D.len+2*(items D L I.capacity I.ids m).length+cs.size+
    3*(representativePairs cs I.representatives).length+
    2*(pairs I.capacity cs).length+4

theorem scoreVisits_le (D : DNAGenome) (L : ℕ) (I : LocalIndex D)
    (m : Matcher) (hL : 0<L) (hLG : L≤D.len)
    (hcap : I.capacity≤4*D.len+1)
    (hrep : I.representatives.length≤D.len) :
    scoreVisits D L I m≤35*D.len+7 := by
  unfold scoreVisits
  dsimp only
  rw [reportCircular_length _ _ _ hL,items_length _ _ _ _ _ hL,
    localCells_size,reps_length,pairs_length]
  have h := reportWork_le D L hLG
  omega

/-- The actual local index and all candidate scoring passes. Include
junction buckets, representative construction and minimum rotation,
which may run only in the no-junction case. Minimum rotation uses at
most 3G loop steps and 6G actual symbol comparisons; both are charged.
-/
def candidateVisits (D : DNAGenome) (L : ℕ) (m : Matcher) : ℕ :=
  let I := indexer minStart L D
  indexVisits D L+2*flagsWork D.len I.capacity+
    2*D.len+I.representatives.length+3*D.len+boothComps D.sym D.len_pos+
    scoreVisits D L I m

theorem candidateVisits_le (D : DNAGenome) (L : ℕ) (m : Matcher)
    (hL : 0<L) (hLG : L≤D.len) :
    candidateVisits D L m≤140*D.len+29 := by
  let I := indexer minStart L D
  have hcap : I.capacity≤4*D.len+1 := by
    have h := indexer_cap minStart L D
    change I.capacity≤2*(D.len+L-1)+1 at h
    omega
  have hrep : I.representatives.length≤D.len := indexer_rep_length _ _ _
  have hj := local_post_index_linear minStart D L hLG
  have hi := indexVisits_le D L hLG
  have hm := booth_comps_linear D.sym D.len_pos
  have hs := scoreVisits_le D L I m hL hLG hcap hrep
  change indexVisits D L+2*flagsWork D.len I.capacity+
    2*D.len+I.representatives.length+3*D.len+boothComps D.sym D.len_pos+
    scoreVisits D L I m≤_
  change 2*flagsWork D.len I.capacity+I.representatives.length≤25*D.len+8 at hj
  omega

theorem sum_map_le {A : Type} (xs : List A) (f : A → ℕ) (k : ℕ)
    (h : ∀ x∈xs,f x≤k) : (xs.map f).sum≤xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul]
    omega

/-- Every successful placement invokes candidateScore at most once in
the actual scan. Its charge is linear in L, uniformly in n. -/
theorem candidates_work_le (L n t : ℕ) (x : Fin (n/3) → DNARead L)
    (m : Matcher) (hL : 2≤L) :
    ((nearList L n t x).map (fun D => candidateVisits D L m)).sum≤
      225*L*nearAttempts L n t := by
  have hs := sum_map_le (nearList L n t x) (fun D => candidateVisits D L m)
    (225*L) (by
      intro D hD
      have hg := nearList_length_gt L n t x D hD
      have hcap := nearList_cap L n t x D hD
      have hr := nearRmax_le_half L n t
      have hh := candidateVisits_le D L m (by omega) (by omega)
      have hhalf : 2*(L/2)≤L := by omega
      omega)
  calc
    _ ≤ (nearList L n t x).length*(225*L) := hs
    _ ≤ nearAttempts L n t*(225*L) :=
      Nat.mul_le_mul_right _ (nearList_length_le L n t x)
    _ = _ := by ring

/-- Charge O(L) per attempted placement, not per surviving candidate.
The bound also includes the outer pair scan when rmax=0. In the
successful pair guard it has at most n/6 iterations. -/
def generationVisits (L n t : ℕ) : ℕ :=
  1+4*(if 2*nearQ t≤n/3 then nearQ t else 0)+
    nearAttempts L n t*(2*L+12)

theorem generationVisits_le (L n t : ℕ) (hL : 2≤L) :
    generationVisits L n t≤1+4*n+8*L*nearAttempts L n t := by
  unfold generationVisits
  have hq : (if 2*nearQ t≤n/3 then nearQ t else 0)≤n := by
    split_ifs <;> omega
  have h := Nat.mul_le_mul_left (nearAttempts L n t) (by omega : 2*L+12≤8*L)
  nlinarith

theorem attempt_scaled_le (L n t : ℕ) :
    L*nearAttempts L n t≤32*n*L := by
  have ha := Nat.mul_le_mul_left L (nearAttempts_le L n t)
  have hb := nearRmax_mul_le L n t
  unfold nearPlacementBound nearQ at ha
  calc L*nearAttempts L n t ≤ L*(32*t*nearRmax L n t*L) := ha
    _ = 32*L*(nearRmax L n t*(L*t)) := by ring
    _ ≤ 32*L*n := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

/-- Near branch, including the entire enumeration, local indices,
scoring, and one integer winner-comparison per successful candidate.
This is an explicit visit envelope; fixed primitive word costs still
need to be composed with it. -/
def nearVisits (L n t : ℕ) (x : Fin (n/3) → DNARead L) (m : Matcher) : ℕ :=
  generationVisits L n t+
    ((nearList L n t x).map (fun D => candidateVisits D L m)).sum+
    (nearList L n t x).length

theorem nearVisits_le (L n t : ℕ) (x : Fin (n/3) → DNARead L) (m : Matcher)
    (hL : 2≤L) :
    nearVisits L n t x m≤7500*n*L+1 := by
  have ha := attempt_scaled_le L n t
  have hg := generationVisits_le L n t hL
  have hs := candidates_work_le L n t x m hL
  have hl := nearList_length_le L n t x
  have h1 : nearAttempts L n t≤L*nearAttempts L n t := by
    simpa using Nat.mul_le_mul_right (nearAttempts L n t) (show 1≤L by omega)
  have hn : n≤n*L := by
    simpa using Nat.mul_le_mul_left n (show 1≤L by omega)
  unfold nearVisits
  have ha' : L*nearAttempts L n t≤32*(n*L) := by simpa [Nat.mul_assoc] using ha
  have hg' : generationVisits L n t≤1+4*n+8*(L*nearAttempts L n t) := by simpa [Nat.mul_assoc] using hg
  have hs' : ((nearList L n t x).map (fun D => candidateVisits D L m)).sum≤225*(L*nearAttempts L n t) := by simpa [Nat.mul_assoc] using hs
  change generationVisits L n t + ((nearList L n t x).map (fun D => candidateVisits D L m)).sum + (nearList L n t x).length ≤ 7500*n*L+1
  rw [Nat.mul_assoc]
  omega

#print axioms scoreVisits_le
#print axioms candidateVisits_le
#print axioms nearVisits_le
end AssemblyP1.CleanNearRuntime
