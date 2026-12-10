import AssemblyP1.CleanLogArray
import AssemblyP1.CleanLargeLengthSelection

/-! Use a single materialized capped log table instead of evaluating a
transcendental approximation for every pair. All queried multiplicities
are bounded by the candidate's length. -/
namespace AssemblyP1.CleanCappedScore
open CleanLogArray CleanLogPrecision CleanSparseCoverageScore
open CleanLargeLengthSelection CleanLargeEvaluation CleanLargeCountVector
open CleanLargeScore CleanObservedGraph

theorem accumulate_congr (f g : ℕ → ℕ) (xs : List (ℕ × ℕ))
    (h : ∀ p ∈ xs, f p.2 = g p.2) :
    accumulate f xs = accumulate g xs := by
  rw [accumulate_spec,accumulate_spec]
  congr 2
  apply List.map_congr_left
  intro p hp
  rw [h p hp]

theorem sparseScore_congr (f g : ℕ → ℕ) (m h : ℕ) (xs : List (ℕ × ℕ))
    (hf : ∀ p ∈ xs, f p.2 = g p.2)
    (hh : f h = g h) (h2 : f 2 = g 2) :
    sparseScore f m h xs = sparseScore g m h xs := by
  unfold sparseScore
  rw [accumulate_congr f g xs hf,hh,h2]

def tableLookup (n L cap : ℕ) : ℕ → ℕ :=
  let a := CleanLogArray.build n L cap
  fun j => a[j]!

theorem capped_sparseScore (n L cap m h : ℕ) (xs : List (ℕ × ℕ))
    (hh : h ≤ cap) (hx : ∀ p ∈ xs,p.2 ≤ cap) :
    sparseScore (tableLookup n L cap) m h xs =
      sparseScore (logTable (n+L)) m h xs := by
  apply sparseScore_congr
  · intro p hp
    exact lookup_build n L cap p.2 ((hx p hp).trans (le_max_right _ _))
  · exact lookup_build n L cap h (hh.trans (le_max_right _ _))
  · exact lookup_build n L cap 2 (le_max_left _ _)

theorem weight_le_total {L K : ℕ} (xs : Weighted L K)
    (p : Arc L K × ℕ) (hp : p ∈ xs) : p.2 ≤ total xs := by
  unfold total
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨p,hp,rfl⟩)

theorem validated_weights_bound {L K h : ℕ} (xs : Weighted L K)
    (hv : validate L h K xs = true) :
    ∀ p ∈ holdoutPairs xs,p.2 ≤ h := by
  unfold validate at hv
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
  have ht : total xs=h := hv.1.2
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact (weight_le_total xs q hq).trans_eq ht

theorem eval_capped_eq {L K n h cap : ℕ} (hh : h ≤ cap)
    (es : List (Arc L K)) (observed : Arc L K → ℕ)
    (isRep : Arc L K → Bool) :
    evaluateLength L K n h es observed isRep (tableLookup n L cap) =
      evaluateLength L K n h es observed isRep (logTable (n+L)) := by
  unfold evaluateLength
  dsimp only
  split_ifs with hg
  swap
  · rfl
  simp only [Bool.and_eq_true] at hg
  have hv := hg.1.1
  rw [capped_sparseScore n L cap _ h _ hh
    (fun p hp => (validated_weights_bound _ hv p hp).trans hh)]

theorem lengthScore_capped_eq {L K n h cap : ℕ} (hh : h ≤ cap)
    (es : List (Arc L K)) (observed : Arc L K → ℕ)
    (isRep : Arc L K → Bool) :
    lengthScore L K n es observed isRep (tableLookup n L cap) h =
      lengthScore L K n es observed isRep (logTable (n+L)) h := by
  unfold lengthScore
  rw [eval_capped_eq hh]

#print axioms capped_sparseScore
#print axioms eval_capped_eq
end AssemblyP1.CleanCappedScore
