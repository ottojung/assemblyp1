import AssemblyP1.FiniteReadRecovery

namespace AssemblyP1.ConfidenceFreeObstruction

open Finset Filter FiniteReadRecovery
open scoped Classical BigOperators Topology

variable {W : Type*} [Fintype W]

/-- Pointwise domination of finite iid experiments propagates to all
randomized decision probabilities on their sample space. -/
theorem iid_weighted_domination (p q : W → ℝ) (hq : ∀ w, 0 ≤ q w) (r : ℝ)
    (hdom : ∀ w, q w ≤ r * p w) (n : ℕ)
    (f : (Fin n → W) → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (∑ t, tupleLikelihood q n t * f t) ≤
      r ^ n * ∑ t, tupleLikelihood p n t * f t := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have hprod : tupleLikelihood q n t ≤ r ^ n * tupleLikelihood p n t := by
    unfold tupleLikelihood
    calc
      (∏ i : Fin n, q (t i)) ≤ ∏ i : Fin n, r * p (t i) :=
        Finset.prod_le_prod₀ (fun i _ => hq (t i)) (fun i _ => hdom (t i))
      _ = r ^ n * ∏ i : Fin n, p (t i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ (r ^ n * tupleLikelihood p n t) * f t :=
      mul_le_mul_of_nonneg_right hprod (hf t)
    _ = _ := by ring

/-- A universally consistent estimator cannot have a geometric error
upper bound at a truth approached by alternatives in the one-sided
likelihood-ratio sense. The output probabilities permit randomized
estimators and need only satisfy the stated disjointness constraint. -/
theorem no_geometric_error_at_accumulation {Θ : Type*}
    (law : Θ → W → ℝ) (hlaw : ∀ θ, IsPmf (law θ)) (θ₀ : Θ)
    (f : (n : ℕ) → (Fin n → W) → Θ → ℝ)
    (hf : ∀ n t θ, 0 ≤ f n t θ ∧ f n t θ ≤ 1)
    (hdisjoint : ∀ n t θ, θ ≠ θ₀ → f n t θ ≤ 1 - f n t θ₀)
    (hacc : ∀ r : ℝ, 1 < r →
      ∃ θ, θ ≠ θ₀ ∧ ∀ w, law θ w ≤ r * law θ₀ w)
    (hconsistent : ∀ θ, θ ≠ θ₀ →
      Tendsto (fun n : ℕ => ∑ t, tupleLikelihood (law θ) n t * f n t θ)
        atTop (𝓝 1)) :
    ¬ ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
      ∀ᶠ n : ℕ in atTop,
        (∑ t, tupleLikelihood (law θ₀) n t * (1 - f n t θ₀)) ≤ a ^ n := by
  rintro ⟨a, ha0, ha1, ha⟩
  let b : ℝ := (a+1)/2
  have hb0 : 0 < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hab : a < b := by dsimp [b]; linarith
  let r : ℝ := b⁻¹
  have hr1 : 1 < r := (one_lt_inv₀ hb0).2 hb1
  have hr0 : 0 ≤ r := by linarith
  have hra : r*a < 1 := (inv_mul_lt_one₀ hb0).2 hab
  obtain ⟨θ, hne, hdom⟩ := hacc r hr1
  have hle : ∀ᶠ n : ℕ in atTop,
      (∑ t, tupleLikelihood (law θ) n t * f n t θ) ≤ (r*a)^n := by
    filter_upwards [ha] with n hn
    calc
      _ ≤ r^n * ∑ t, tupleLikelihood (law θ₀) n t * f n t θ :=
        iid_weighted_domination (law θ₀) (law θ) (hlaw θ).1
          r hdom n _ (fun t => (hf n t θ).1)
      _ ≤ r^n * ∑ t, tupleLikelihood (law θ₀) n t * (1-f n t θ₀) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0 _)
        apply Finset.sum_le_sum
        intro t _
        exact mul_le_mul_of_nonneg_left (hdisjoint n t θ hne)
          (tupleLikelihood_nonneg _ _ _ (hlaw θ₀).1)
      _ ≤ r^n * a^n := mul_le_mul_of_nonneg_left hn (pow_nonneg hr0 _)
      _ = (r*a)^n := (mul_pow r a n).symm
  have hz : Tendsto (fun n : ℕ => (r*a)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hr0 ha0) hra
  have hc : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto (hconsistent θ hne) hz hle
  norm_num at hc

#print axioms no_geometric_error_at_accumulation

end AssemblyP1.ConfidenceFreeObstruction
