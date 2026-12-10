import AssemblyP1.CleanArrayBalance

/-! Fold of the indexed `Array Int` balance update over edge
multiplicities, with size and total-sum invariants.

Remaining gap (explicit): the per-index invariant equating the folded array
entry to the flow balance (out-sum minus in-sum at each vertex) is not yet
proved; only the size and total-sum invariants are checked here. -/

namespace AssemblyP1.CleanArrayFold

open AssemblyP1.CleanArrayBalance

/-- Fold `updateTwo` over a list of indexed weighted edges, keeping the array
size fixed at `m`. -/
def foldUpdates (m : ℕ) :
    (l : List (Fin m × Fin m × ℤ)) → (a : Array ℤ) → a.size = m → Array ℤ
  | [], a, _ => a
  | (i, j, w) :: rest, a, hm =>
      foldUpdates m rest
        (updateTwo a ⟨i.val, by rw [hm]; exact i.isLt⟩
          ⟨j.val, by rw [hm]; exact j.isLt⟩ w)
        (by rw [size_updateTwo]; exact hm)

/-- Size invariant of the multiplicity fold. -/
theorem foldUpdates_size (m : ℕ) :
    ∀ (l : List (Fin m × Fin m × ℤ)) (a : Array ℤ) (hm : a.size = m),
      (foldUpdates m l a hm).size = m
  | [], _, hm => hm
  | (_i, _j, _w) :: rest, _a, _hm => foldUpdates_size m rest _ _

/-- Total-sum invariant of the multiplicity fold: every edge update cancels. -/
theorem foldUpdates_sum (m : ℕ) :
    ∀ (l : List (Fin m × Fin m × ℤ)) (a : Array ℤ) (hm : a.size = m),
      (foldUpdates m l a hm).sum = a.sum
  | [], _, _ => rfl
  | (i, j, w) :: rest, a, hm =>
      (foldUpdates_sum m rest _ _).trans
        (sum_updateTwo a ⟨i.val, by rw [hm]; exact i.isLt⟩
          ⟨j.val, by rw [hm]; exact j.isLt⟩ w)

#print axioms foldUpdates_size
#print axioms foldUpdates_sum

end AssemblyP1.CleanArrayFold
