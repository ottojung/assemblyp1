import AssemblyP1.BESTCount

/-! The decreasing-rank certificate used in BESTCount is precisely the
usual directed arborescence condition, not an extra restriction. -/
namespace AssemblyP1.BESTTreePaths
open BESTCount BESTLastExit
open scoped Classical
variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (tail head : E → V)

noncomputable def next {A : List E} {r : V} (t : ExitChoice tail A r) (v : V) : V :=
  if h : Active tail A r v then head (t ⟨v,h⟩).val else v

omit [DecidableEq E] in
theorem next_root {A : List E} {r : V} (t : ExitChoice tail A r) :
    next tail head t r = r := by
  simp [next,Active]

omit [DecidableEq E] in
theorem next_active_or_root {A : List E} {r : V} (t : ExitChoice tail A r)
    (hb : balanced tail head A) (v : ActiveVertex tail A r) :
    next tail head t v.val=r ∨ Active tail A r (next tail head t v.val) := by
  rw [next,dite_eq_left v.property]
  by_cases h : head (t v).val=r
  · exact Or.inl h
  · right
    refine ⟨h,?_⟩
    have he : (t v).val ∈ A := (List.mem_filter.mp (t v).property).1
    have hi : (t v).val ∈ incoming head A (head (t v).val) := by
      simp [incoming,he]
    have hp := List.length_pos_of_mem hi
    rw [← hb] at hp
    exact List.length_pos_iff_ne_nil.mp hp

omit [DecidableEq E] in
/-- The rank condition is equivalent to every nonroot active vertex
reaching the root by following the chosen outgoing edges. -/
theorem treeRank_iff_reaches {A : List E} {r : V}
    (t : ExitChoice tail A r) (hb : balanced tail head A) :
    TreeRank tail head t ↔ ∀ v : ActiveVertex tail A r,
      ∃ n : ℕ, (next tail head t)^[n] v.val=r := by
  classical
  constructor
  · rintro ⟨rank,hrank⟩
    have H (k : ℕ) : ∀ v : ActiveVertex tail A r, rank v.val=k →
        ∃ n : ℕ, (next tail head t)^[n] v.val=r := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro v hv
        rcases next_active_or_root tail head t hb v with he | ha
        · exact ⟨1,by simpa using he⟩
        · let w : ActiveVertex tail A r := ⟨next tail head t v.val,ha⟩
          have hl : rank w.val<k := by
            change rank (next tail head t v.val)<k
            rw [next,dite_eq_left v.property,← hv]
            exact hrank v
          obtain ⟨n,hn⟩ := ih _ hl w rfl
          exact ⟨n+1,(Function.iterate_succ_apply _ _ _).trans hn⟩
    intro v
    exact H _ v rfl
  · intro hreach
    let f := next tail head t
    let rank : V → ℕ := fun v =>
      if h : ∃ n : ℕ, f^[n] v=r then Nat.find h else 0
    refine ⟨rank,?_⟩
    intro v
    have he : ∃ n : ℕ, f^[n] v.val=r := hreach v
    have hp : 0<Nat.find he := Nat.find_pos he |>.mpr v.property.1
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hhit := Nat.find_spec he
    rw [hn,Function.iterate_succ_apply] at hhit
    have hnext : ∃ m : ℕ, f^[m] (f v.val)=r := ⟨n,hhit⟩
    have hmin := Nat.find_min' hnext hhit
    have hx : f v.val = head (t v).val := by
      dsimp [f]
      rw [next,dite_eq_left v.property]
    change rank (head (t v).val)<rank v.val
    rw [← hx]
    unfold rank
    rw [dite_eq_left he,dite_eq_left hnext,hn]
    omega

#print axioms treeRank_iff_reaches
end AssemblyP1.BESTTreePaths
