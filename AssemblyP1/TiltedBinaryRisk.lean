import AssemblyP1.FiniteReadRecovery
import Mathlib.Analysis.MeanInequalities

namespace AssemblyP1.TiltedBinaryRisk

open Finset FiniteReadRecovery
open scoped Classical BigOperators

variable {W : Type*} [Fintype W]

/-- Pointwise identity on the common positive support. -/
theorem min_eq_sqrt_mul_exp (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    min a b = Real.sqrt (a*b) *
      Real.exp (-|Real.log b - Real.log a|/2) := by
  have hs : Real.sqrt (a*b) =
      Real.exp ((Real.log a+Real.log b)/2) := by
    have hp : 0 < Real.exp ((Real.log a+Real.log b)/2) := Real.exp_pos _
    have he : Real.exp ((Real.log a+Real.log b)/2)^2 = a*b := by
      rw [pow_two, ← Real.exp_add]
      rw [show (Real.log a + Real.log b)/2 +
          (Real.log a + Real.log b)/2 = Real.log a+Real.log b by ring,
        Real.exp_add, Real.exp_log ha, Real.exp_log hb]
    nlinarith [Real.sq_sqrt (mul_nonneg ha.le hb.le), Real.sqrt_nonneg (a*b),
      sq_nonneg (Real.sqrt (a*b) - Real.exp ((Real.log a+Real.log b)/2))]
  rw [hs, ← Real.exp_add]
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha h))]
    rw [show (Real.log a+Real.log b)/2+(-(Real.log b-Real.log a))/2 = Real.log a by ring,
      Real.exp_log ha]
  · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hb h))]
    rw [show (Real.log a+Real.log b)/2+(-(-(Real.log b-Real.log a)))/2 = Real.log b by ring,
      Real.exp_log hb]

/-- Normalized square-root tilt, used on arbitrary finite experiments.
At coordinates outside common support its weight is zero. -/
noncomputable def tilt (p q : W → ℝ) (w : W) : ℝ :=
  Real.sqrt (p w*q w) / hellinger p q

theorem tilt_nonneg (p q : W → ℝ) (hpq : 0 < hellinger p q) (w : W) :
    0 ≤ tilt p q w := div_nonneg (Real.sqrt_nonneg _) hpq.le

theorem tilt_sum (p q : W → ℝ) (hpq : 0 < hellinger p q) :
    ∑ w, tilt p q w = 1 := by
  unfold tilt
  rw [← Finset.sum_div]
  change hellinger p q / hellinger p q = 1
  exact div_self hpq.ne'

/-- A finite-experiment lower bound with the sharp first-order affinity
exponent. Unlike the usual squared-affinity bound, its correction
depends on the tilted expected absolute log likelihood ratio. -/
theorem tilted_binary_risk (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hpq : 0 < hellinger p q) (f : W → ℝ)
    (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1) :
    hellinger p q * Real.exp
      (-(∑ w, tilt p q w * |Real.log (q w)-Real.log (p w)|)/2) / 2 ≤
      max (∑ w, p w*(1-f w)) (∑ w, q w*f w) := by
  let z := fun w => -|Real.log (q w)-Real.log (p w)|/2
  have hj := convexOn_exp.map_sum_le
    (t := (Finset.univ : Finset W)) (w := tilt p q) (p := z)
    (fun w _ => tilt_nonneg p q hpq w) (tilt_sum p q hpq)
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  have hj' : Real.exp (-(∑ w, tilt p q w * |Real.log (q w)-Real.log (p w)|)/2)
      ≤ ∑ w, tilt p q w * Real.exp (z w) := by
    convert hj using 2
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w _
    dsimp [z]
    ring
  have hm : hellinger p q * (∑ w, tilt p q w * Real.exp (z w)) =
      ∑ w, min (p w) (q w) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    unfold tilt
    rw [← mul_assoc, mul_div_cancel₀ _ hpq.ne']
    by_cases hpa : p w = 0
    · simp [hpa, min_eq_left (hq.1 w)]
    by_cases hqa : q w = 0
    · simp [hqa, min_eq_right (hp.1 w)]
    exact (min_eq_sqrt_mul_exp _ _
      (lt_of_le_of_ne (hp.1 w) (Ne.symm hpa))
      (lt_of_le_of_ne (hq.1 w) (Ne.symm hqa))).symm
  have hmin : (∑ w, min (p w) (q w)) ≤
      ∑ w, (p w*(1-f w)+q w*f w) := by
    apply Finset.sum_le_sum
    intro w _
    rcases le_total (p w) (q w) with h|h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (hf w).1]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hf w).2)]
  have h := mul_le_mul_of_nonneg_left hj' hpq.le
  rw [hm] at h
  rw [Finset.sum_add_distrib] at hmin
  linarith [le_max_left (∑ w, p w*(1-f w)) (∑ w, q w*f w),
    le_max_right (∑ w, p w*(1-f w)) (∑ w, q w*f w)]

#print axioms min_eq_sqrt_mul_exp
#print axioms tilted_binary_risk

end AssemblyP1.TiltedBinaryRisk
