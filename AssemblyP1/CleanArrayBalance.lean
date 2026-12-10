import AssemblyP1.CleanIndexedEuler

/-! Indexed integer-array balance update.

`updateTwo` performs the real mutable-style array update of the one-pass
balance: `+w` at the prefix index and `-w` at the suffix index.  We prove
the size invariant, the get behaviour at both endpoints and elsewhere, and
that the total sum is preserved.

Remaining gap (explicit): folding `updateTwo` over the support and the
stack-based Hierholzer transition are not part of this file. -/

namespace AssemblyP1.CleanArrayBalance

open Finset

/-- Two-index integer update: add `w` at `i` and subtract it at `j`. -/
def updateTwo (a : Array ℤ) (i j : Fin a.size) (w : ℤ) : Array ℤ :=
  let a1 := a.set i.val (a[i.val] + w) i.isLt
  a1.set j.val (a1[j.val]'(by rw [Array.size_set]; exact j.isLt) - w)
    (by rw [Array.size_set]; exact j.isLt)

/-- Size invariant of the two-index update. -/
theorem size_updateTwo (a : Array ℤ) (i j : Fin a.size) (w : ℤ) :
    (updateTwo a i j w).size = a.size := by
  unfold updateTwo
  rw [Array.size_set, Array.size_set]

theorem get_updateTwo_left (a : Array ℤ) (i j : Fin a.size) (w : ℤ)
    (hij : i ≠ j) :
    (updateTwo a i j w)[i.val]'(by rw [size_updateTwo]; exact i.isLt) = a[i.val] + w := by
  unfold updateTwo
  rw [Array.getElem_set]
  rw [ite_eq_right (by intro h; exact hij (Fin.ext h.symm))]
  rw [Array.getElem_set_self]

theorem get_updateTwo_right (a : Array ℤ) (i j : Fin a.size) (w : ℤ)
    (hij : i ≠ j) :
    (updateTwo a i j w)[j.val]'(by rw [size_updateTwo]; exact j.isLt) = a[j.val] - w := by
  unfold updateTwo
  rw [Array.getElem_set_self]
  rw [Array.getElem_set]
  rw [ite_eq_right (by intro h; exact hij (Fin.ext h))]

theorem get_updateTwo_other (a : Array ℤ) (i j k : Fin a.size) (w : ℤ)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (updateTwo a i j w)[k.val]'(by rw [size_updateTwo]; exact k.isLt) = a[k.val] := by
  unfold updateTwo
  rw [Array.getElem_set]
  rw [ite_eq_right (by intro h; exact hkj (Fin.ext h).symm)]
  rw [Array.getElem_set]
  rw [ite_eq_right (by intro h; exact hki (Fin.ext h).symm)]

/-- Sum of a list after setting one entry. -/
theorem List.sum_set (l : List ℤ) (i : ℕ) (x : ℤ) (h : i < l.length) :
    (l.set i x).sum = l.sum - l[i] + x := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
      cases i with
      | zero => simp [add_comm]
      | succ i =>
          simp only [List.set_cons_succ, List.sum_cons, List.length_cons] at h ⊢
          rw [ih i (by omega)]
          simp
          ring

/-- Sum of an array after setting one entry. -/
theorem Array.sum_set (a : Array ℤ) (i : ℕ) (x : ℤ) (h : i < a.size) :
    (a.set i x h).sum = a.sum - a[i] + x := by
  rw [← Array.sum_toList, ← Array.sum_toList]
  rw [Array.toList_set]
  rw [List.sum_set _ _ _ (by rw [Array.length_toList]; exact h)]
  have h2 : a.toList[i]'(by rw [Array.length_toList]; exact h) = a[i] :=
    Array.getElem_toList _
  rw [h2]

/-- Total sum is preserved by the two-index update. -/
theorem sum_updateTwo (a : Array ℤ) (i j : Fin a.size) (w : ℤ) :
    (updateTwo a i j w).sum = a.sum := by
  unfold updateTwo
  rw [Array.sum_set]
  by_cases hij : i = j
  · subst hij
    rw [Array.getElem_set_self]
    rw [Array.sum_set]
    ring
  · rw [Array.getElem_set]
    rw [ite_eq_right (by intro h; exact hij (Fin.ext h))]
    rw [Array.sum_set]
    ring

#print axioms size_updateTwo
#print axioms get_updateTwo_left
#print axioms get_updateTwo_right
#print axioms get_updateTwo_other
#print axioms sum_updateTwo

end AssemblyP1.CleanArrayBalance
