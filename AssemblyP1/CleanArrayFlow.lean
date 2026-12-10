import AssemblyP1.CleanArrayFold

/-! Pointwise flow balance of the actual indexed multiplicity fold. -/
namespace AssemblyP1.CleanArrayFlow
open CleanArrayBalance CleanArrayFold

theorem updateTwo_at (a : Array ℤ) (i j k : Fin a.size) (w : ℤ) :
    (updateTwo a i j w)[k.val]! =
      a[k.val]! + (if i=k then w else 0) - (if j=k then w else 0) := by
  rw [getElem!_pos (updateTwo a i j w) k.val (by rw [size_updateTwo]; exact k.isLt),
    getElem!_pos a k.val k.isLt]
  by_cases hi : i=k
  · subst k
    by_cases hj : j=i
    · subst j
      unfold updateTwo
      rw [Array.getElem_set_self,Array.getElem_set_self]
      simp
    · rw [get_updateTwo_left a i j w (Ne.symm hj)]
      simp [hj]
  · by_cases hj : j=k
    · subst k
      rw [get_updateTwo_right a i j w hi]
      simp [hi]
    · rw [get_updateTwo_other a i j k w (Ne.symm hi) (Ne.symm hj)]
      simp [hi,hj]

def flow {m : ℕ} (v : Fin m) (es : List (Fin m × Fin m × ℤ)) : ℤ :=
  (es.map (fun (i,j,w) => (if i=v then w else 0)-(if j=v then w else 0))).sum

theorem fold_at (m : ℕ) (es : List (Fin m × Fin m × ℤ))
    (a : Array ℤ) (hm : a.size=m) (v : Fin m) :
    (foldUpdates m es a hm)[v.val]! = a[v.val]! + flow v es := by
  induction es generalizing a with
  | nil => simp [foldUpdates,flow]
  | cons e es ih =>
    obtain ⟨i,j,w⟩ := e
    let i' : Fin a.size := ⟨i.val,by rw [hm]; exact i.isLt⟩
    let j' : Fin a.size := ⟨j.val,by rw [hm]; exact j.isLt⟩
    let v' : Fin a.size := ⟨v.val,by rw [hm]; exact v.isLt⟩
    have hm' : (updateTwo a i' j' w).size=m := (size_updateTwo a i' j' w).trans hm
    change (foldUpdates m es (updateTwo a i' j' w) hm')[v.val]! = _
    rw [ih _ hm']
    have h := updateTwo_at a i' j' v' w
    have hi : i'=v' ↔ i=v := by simp [i',v',Fin.ext_iff]
    have hj : j'=v' ↔ j=v := by simp [j',v',Fin.ext_iff]
    simp only [hi,hj] at h
    change (updateTwo a i' j' w)[v.val]! = _ at h
    rw [h]
    simp [v',flow]
    ring

theorem zero_fold_at (m : ℕ) (es : List (Fin m × Fin m × ℤ)) (v : Fin m) :
    (foldUpdates m es (Array.replicate m 0) (by simp))[v.val]! = flow v es := by
  rw [fold_at]
  rw [getElem!_pos _ _ (by simpa only [Array.size_replicate] using v.isLt)]
  simp

/-- The actual balance decision scans only the indexed vertex array. -/
def balanced (m : ℕ) (es : List (Fin m × Fin m × ℤ)) : Bool :=
  let a := foldUpdates m es (Array.replicate m 0) (by simp)
  (List.ofFn (fun v : Fin m => a[v.val]!)).all (fun w => w == 0)

theorem balanced_iff (m : ℕ) (es : List (Fin m × Fin m × ℤ)) :
    balanced m es=true ↔ ∀ v : Fin m,flow v es=0 := by
  unfold balanced
  dsimp only
  rw [List.all_eq_true]
  constructor
  · intro h v
    have hh := h _ (List.mem_ofFn.mpr ⟨v,rfl⟩)
    simpa only [beq_iff_eq,zero_fold_at] using hh
  · intro h w hw
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hw
    simpa only [beq_iff_eq,zero_fold_at] using h v

#print axioms balanced_iff
#print axioms updateTwo_at
#print axioms fold_at
#print axioms zero_fold_at
-- Executable regressions for parallel weights, loops, empty supports and cycles.
#guard balanced 2 [(0, 1, 3), (1, 0, 3)]
#guard !(balanced 2 [(0, 1, 3), (1, 0, 2)])
#guard balanced 1 [(0, 0, 900)]
#guard balanced 0 []
#guard balanced 3 [(0, 1, 7), (1, 2, 7), (2, 0, 7)]
#guard !(balanced 3 [(0, 1, 7), (1, 2, 7)])

end AssemblyP1.CleanArrayFlow
