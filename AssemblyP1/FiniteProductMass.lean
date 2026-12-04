import Mathlib

/-! Finite independent-product weights and exact coordinatewise
pushforward. These lemmas apply to nonidentical coordinate laws. -/
namespace AssemblyP1.FiniteProductMass

open Finset
open scoped BigOperators Classical

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

noncomputable def weight (p : I → X → ℝ) (r : I → X) : ℝ :=
  ∏ i, p i (r i)

omit [Fintype X] in
theorem weight_nonneg (p : I → X → ℝ) (hp : ∀ i x, 0 ≤ p i x) (r : I → X) :
    0 ≤ weight p r := Finset.prod_nonneg (fun i _ => hp i (r i))

theorem sum_weight [DecidableEq I] (p : I → X → ℝ) :
    ∑ r : I → X, weight p r = ∏ i, ∑ x, p i x := by
  classical
  have h := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset X)) p
  rw [Fintype.piFinset_univ] at h
  exact h.symm

theorem sum_weight_one [DecidableEq I] (p : I → X → ℝ) (hp : ∀ i, ∑ x, p i x = 1) :
    ∑ r : I → X, weight p r = 1 := by
  rw [sum_weight]
  simp [hp]

noncomputable def push [DecidableEq Y] (p : I → X → ℝ) (g : I → X → Y) (i : I) (y : Y) : ℝ :=
  ∑ x, if g i x = y then p i x else 0

omit [Fintype Y] in
/-- Product law of the coordinatewise image, proved by distributing the
finite products over the coordinate fibers. -/
theorem weight_push [DecidableEq I] [DecidableEq Y] (p : I → X → ℝ) (g : I → X → Y) (s : I → Y) :
    weight (push p g) s = ∑ r : I → X, if (fun i => g i (r i)) = s then weight p r else 0 := by
  classical
  let q : I → X → ℝ := fun i x => if g i x = s i then p i x else 0
  change (∏ i, ∑ x, q i x) = _
  rw [← sum_weight q]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : (fun i => g i (r i)) = s
  · simp only [h,ite_true]
    unfold weight
    apply Finset.prod_congr rfl
    intro i _
    have hi := congrFun h i
    simp [q,hi]
  · rw [ite_eq_right h]
    push Not at h
    have hh : ∃ i, g i (r i) ≠ s i := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨i,hi⟩ := hh
    unfold weight
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [q,hi]

theorem expectation_push [DecidableEq I] [DecidableEq Y] (p : I → X → ℝ) (g : I → X → Y) (F : (I → Y) → ℝ) :
    (∑ s : I → Y, weight (push p g) s * F s) =
      ∑ r : I → X, weight p r * F (fun i => g i (r i)) := by
  classical
  simp_rw [weight_push,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single_of_mem (fun i => g i (r i)) (Finset.mem_univ _)]
  · simp
  · intro s _ hs
    simp [Ne.symm hs]

omit [Fintype X] in
/-- Product weights across a rectangular array, factored into row laws. -/
theorem weight_rows {J K : Type*} [Fintype J] [Fintype K] (p : J → X → ℝ)
    (r : J → K → X) :
    (∏ jk : J × K, p jk.1 (r jk.1 jk.2)) =
      ∏ j, weight (fun _ : K => p j) (r j) := by
  rw [Fintype.prod_prod_type]
  rfl

#print axioms expectation_push
#print axioms weight_rows

end AssemblyP1.FiniteProductMass
