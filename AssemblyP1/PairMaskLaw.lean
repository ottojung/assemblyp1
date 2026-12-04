import AssemblyP1.BernoulliInverseCount

/-! Split a finite categorical law into a fair coin on two distinguished
positive-probability outcomes and an unmarked residual law. -/
namespace AssemblyP1.PairMaskLaw

open Finset FiniteProductMass FairCoinAtomBound BernoulliInverseCount
open scoped BigOperators Classical

variable {W : Type*} [Fintype W] [DecidableEq W]

noncomputable def pairMass (p : W → ℝ) (a b : W) : ℝ := min (p a) (p b)

noncomputable def maskLaw (p : W → ℝ) (a b : W) : Option W → ℝ
  | none => 2*pairMass p a b
  | some w => p w - (if w = a ∨ w = b then pairMass p a b else 0)

def emit (a b : W) (m : Option W) (c : Bool) : W :=
  match m with
  | some w => w
  | none => if c then a else b

omit [Fintype W] in
theorem maskLaw_nonneg (p : W → ℝ) (a b : W) (hp : ∀ w, 0 ≤ p w) (m : Option W) :
    0 ≤ maskLaw p a b m := by
  cases m with
  | none =>
    unfold maskLaw pairMass
    exact mul_nonneg (by norm_num) (le_min (hp a) (hp b))
  | some w =>
    change 0 ≤ p w - (if w = a ∨ w = b then min (p a) (p b) else 0)
    split_ifs with h
    · rcases h with rfl | rfl
      · exact sub_nonneg.mpr (min_le_left _ _)
      · exact sub_nonneg.mpr (min_le_right _ _)
    · simpa using hp w

theorem maskLaw_sum (p : W → ℝ) (a b : W) (hab : a ≠ b) (hp : ∑ w, p w = 1) :
    ∑ m, maskLaw p a b m = 1 := by
  rw [Fintype.sum_option]
  simp only [maskLaw,Finset.sum_sub_distrib,hp]
  have heq (w : W) :
      (if w=a ∨ w=b then pairMass p a b else 0) =
      (if w=a then pairMass p a b else 0)+(if w=b then pairMass p a b else 0) := by
    by_cases ha : w=a
    · subst w
      simp [hab]
    · by_cases hb : w=b
      · subst w; simp [Ne.symm hab]
      · simp [ha,hb]
  simp_rw [heq,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

omit [Fintype W] in
theorem mask_active_pos (p : W → ℝ) (a b : W) (ha : 0 < p a) (hb : 0 < p b) :
    0 < maskLaw p a b none := by
  unfold maskLaw pairMass
  exact mul_pos (by norm_num) (lt_min ha hb)

theorem mask_active_le_one (p : W → ℝ) (a b : W) (hab : a ≠ b)
    (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) :
    maskLaw p a b none ≤ 1 := by
  calc
    _ ≤ ∑ m, maskLaw p a b m :=
      Finset.single_le_sum (fun m _ => maskLaw_nonneg p a b hp m) (Finset.mem_univ none)
    _ = 1 := maskLaw_sum p a b hab hp1

/-- The emitted value has exactly the original categorical law. -/
theorem emit_mass (p : W → ℝ) (a b : W) (hab : a ≠ b) (w : W) :
    (∑ x : Option W × Bool, if emit a b x.1 x.2 = w then maskLaw p a b x.1 / 2 else 0) = p w := by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  have hnone :
      (∑ c : Bool, if emit a b none c = w then maskLaw p a b none / 2 else 0) =
      (if a=w then pairMass p a b else 0)+(if b=w then pairMass p a b else 0) := by
    rw [Fintype.sum_bool]
    simp [emit,maskLaw]
  have hsome (x : W) :
      (∑ c : Bool, if emit a b (some x) c = w then maskLaw p a b (some x) / 2 else 0) =
      if x=w then maskLaw p a b (some x) else 0 := by
    rw [Fintype.sum_bool]
    by_cases hx : x=w
    · simp [emit,hx]
    · simp [emit,hx]
  rw [hnone,Finset.sum_congr rfl (fun x _ => hsome x)]
  have hsum : (∑ x : W, if x=w then maskLaw p a b (some x) else 0) =
      maskLaw p a b (some w) := by
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
    · simp
    · intro x _ hx
      simp [hx]
  rw [hsum]
  by_cases hwa : w=a
  · subst w
    simp [maskLaw,Ne.symm hab]
  · by_cases hwb : w=b
    · subst w
      simp [maskLaw,hab]
    · simp [maskLaw,Ne.symm hwa,Ne.symm hwb,hwa,hwb]


def active {n : ℕ} (m : Fin n → Option W) : Finset (Fin n) :=
  Finset.univ.filter (fun i => m i = none)

omit [Fintype W] [DecidableEq W] in
theorem active_count {n : ℕ} (m : Fin n → Option W) :
    (active m).card = countTrue (fun i => decide (m i = none)) := by
  unfold active countTrue maskedCount
  simp

/-- The mark indicator is Bernoulli with the mass at none. -/
theorem active_mass (p : W → ℝ) (a b : W) (hab : a ≠ b) (hp1 : ∑ w, p w = 1) (c : Bool) :
    (∑ m : Option W, if decide (m = none) = c then maskLaw p a b m else 0) =
      bern (maskLaw p a b none) c := by
  cases c with
  | true =>
    rw [Fintype.sum_option]
    simp [bern]
  | false =>
    rw [Fintype.sum_option]
    have h := maskLaw_sum p a b hab hp1
    rw [Fintype.sum_option] at h
    simp [bern]
    linarith

/-- The averaged conditional fair-coin bound for a random row of marks. -/
theorem mean_mask_bound (p : W → ℝ) (a b : W) (hab : a ≠ b)
    (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1)
    (ha : 0 < p a) (hb : 0 < p b) (n : ℕ) :
    (∑ m : Fin n → Option W, weight (fun _ : Fin n => maskLaw p a b) m *
      Real.sqrt (2 / (((active m).card:ℝ)+1))) ≤
      Real.sqrt (2 / (((n:ℝ)+1)*maskLaw p a b none)) := by
  classical
  let g : Fin n → Option W → Bool := fun _ m => decide (m = none)
  let F : (Fin n → Bool) → ℝ := fun r => Real.sqrt (2 / ((countTrue r:ℝ)+1))
  have hpush : push (fun _ : Fin n => maskLaw p a b) g =
      (fun _ : Fin n => bern (maskLaw p a b none)) := by
    funext i c
    unfold push g
    exact active_mass p a b hab hp1 c
  have hh := expectation_push (fun _ : Fin n => maskLaw p a b) g F
  rw [hpush] at hh
  have hbound := sqrt_inverse_count_bound (maskLaw p a b none)
    (mask_active_pos p a b ha hb) (mask_active_le_one p a b hab hp hp1) n
  have hEq :
      (∑ m : Fin n → Option W, weight (fun _ : Fin n => maskLaw p a b) m *
        F (fun i => g i (m i))) =
      ∑ m : Fin n → Option W, weight (fun _ : Fin n => maskLaw p a b) m *
        Real.sqrt (2 / (((active m).card:ℝ)+1)) := by
    apply Finset.sum_congr rfl
    intro m _
    congr 1
    unfold F g
    rw [← active_count]
  rw [hEq] at hh
  rw [← hh]
  exact hbound

#print axioms emit_mass
#print axioms mean_mask_bound

end AssemblyP1.PairMaskLaw
