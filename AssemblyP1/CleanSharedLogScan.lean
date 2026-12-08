import AssemblyP1.CleanLargeScanSpec
import AssemblyP1.CleanNearLengthScan

/-! Share one materialized logarithm table between both branch scans.
The guard is computed before the cap is selected; a rejected large
branch cannot request any entries. -/
namespace AssemblyP1.CleanSharedLogScan
open CleanObservedGraph CleanGuardedLengthScan CleanLargeLengthSelection
open CleanCappedScore CleanLogPrecision CleanLargeScanSpec CleanLinearRuntime
open CleanStreamSelection

def capForLarge {L K : ℕ} (n t : ℕ) (es : List (Arc L K))
    (isRep : Arc L K → Bool) (accepted : Bool) : Option ℕ :=
  if accepted then cap? L n t es isRep else none

def sharedCap (L n t : ℕ) (large : Option ℕ) : ℕ :=
  max (L+nearRmax L n t) (large.getD 0)

def runPrepared (L K n : ℕ) (es : List (Arc L K)) (observed : Arc L K → ℕ)
    (isRep : Arc L K → Bool) (large : Option ℕ) (logs : ℕ → ℕ) : Option (ℕ × ℤ) :=
  match large with
  | none => none
  | some h => bestLength L K n h es observed isRep logs

theorem bestLength_shared_eq {L K n h cap : ℕ} (hc : h≤ cap)
    (es : List (Arc L K)) (observed : Arc L K → ℕ) (isRep : Arc L K → Bool) :
    bestLength L K n h es observed isRep (tableLookup n L cap) =
      bestLength L K n h es observed isRep (logTable (n+L)) := by
  unfold bestLength
  apply scan_congr
  intro j hj
  apply lengthScore_capped_eq _ es observed isRep
  have := List.mem_range.mp hj
  omega

theorem prepared_eq (L K n t : ℕ) (es : List (Arc L K)) (observed : Arc L K → ℕ)
    (isRep : Arc L K → Bool) (accepted : Bool) :
    let large := capForLarge n t es isRep accepted
    runPrepared L K n es observed isRep large (tableLookup n L (sharedCap L n t large)) =
      runConnected L K n t es observed isRep accepted := by
  unfold capForLarge runConnected
  dsimp only
  cases accepted with
  | false => rfl
  | true =>
    unfold CleanGuardedLengthScan.run runPrepared
    simp only [ite_true]
    cases hc : cap? L n t es isRep with
    | none => rfl
    | some h =>
      dsimp only
      have hh : h ≤ sharedCap L n t (some h) := le_max_right _ _
      rw [bestLength_shared_eq hh]
      exact (bestLength_capped_eq L K n h es observed isRep).symm

theorem nearCap_le (L n t : ℕ) (large : Option ℕ) :
    L+nearRmax L n t ≤ sharedCap L n t large :=
  le_max_left _ _

#print axioms prepared_eq
end AssemblyP1.CleanSharedLogScan
