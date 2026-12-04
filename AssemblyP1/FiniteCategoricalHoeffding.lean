import Mathlib
import AssemblyP1.FiniteReadRecovery

/-! A finite-sum specialization of Mathlib's Hoeffding lemma.
The product probability is exactly the project's iid tuple model. -/
namespace AssemblyP1.FiniteCategoricalHoeffding

open MeasureTheory ProbabilityTheory FiniteReadRecovery
open scoped BigOperators
open Finset

variable {W : Type*} [Fintype W]

/-- One-step centered MGF for a variable in an interval of length one. -/
theorem mgf_bound (p X : W → ℝ) (hp : IsPmf p)
    (a : ℝ) (hX : ∀ w, a ≤ X w ∧ X w ≤ a + 1)
    (hmean : ∑ w, p w * X w = 0)
    (t : ℝ) (ht : 0 < t) :
    (∑ w, p w * Real.exp (t * X w)) ≤ Real.exp (t^2 / 8) := by
  classical
  let : MeasurableSpace W := ⊤
  let : DiscreteMeasurableSpace W := ⟨fun _ => trivial⟩
  let P : PMF W := PMF.ofFintype (fun w => ENNReal.ofReal (p w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hp.1 w), hp.2, ENNReal.ofReal_one])
  have hsum (f : W → ℝ) : (∫ w, f w ∂P.toMeasure) = ∑ w, p w * f w := by
    rw [PMF.integral_eq_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp [P, ENNReal.toReal_ofReal (hp.1 w), smul_eq_mul]
  have hbound : ∀ᵐ w ∂P.toMeasure, X w ∈ Set.Icc a (a+1) :=
    ae_of_all _ hX
  have hzero : (∫ w, X w ∂P.toMeasure) = 0 := by rw [hsum, hmean]
  have hmgf := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero
    (Measurable.of_discrete (f := X)).aemeasurable hbound hzero ht
  unfold ProbabilityTheory.mgf at hmgf
  rw [hsum] at hmgf
  convert hmgf using 1
  congr 1
  norm_num [Real.norm_eq_abs]; ring

/-- Exact weighted exponential moment of the sum of iid draws. -/
theorem tuple_mgf (p X : W → ℝ) (n : ℕ) (t : ℝ) :
    (∑ r : Fin n → W, tupleLikelihood p n r *
      Real.exp (t * ∑ i, X (r i))) =
      (∑ w, p w * Real.exp (t * X w)) ^ n := by
  classical
  simp_rw [tupleLikelihood, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset W))
    (fun _ w => p w * Real.exp (t * X w))
  rw [Fintype.piFinset_univ] at h
  simpa using h.symm

/-- One-sided Hoeffding bound in the project's exact finite iid event model,
valid for every nonnegative sample size and positive deviation per read. -/
theorem eventProb_sum_ge (p X : W → ℝ) (hp : IsPmf p)
    (a : ℝ) (hX : ∀ w, a ≤ X w ∧ X w ≤ a + 1)
    (hmean : ∑ w, p w * X w = 0)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    eventProb p n (fun r => (n : ℝ) * ε ≤ ∑ i, X (r i))
      ≤ Real.exp (-2 * (n : ℝ) * ε^2) := by
  classical
  let t : ℝ := 4 * ε
  have ht : 0 < t := by dsimp [t]; positivity
  have hterm : ∀ r : Fin n → W,
      (if (n : ℝ) * ε ≤ ∑ i, X (r i) then tupleLikelihood p n r else 0) ≤
      tupleLikelihood p n r * Real.exp (t * ∑ i, X (r i)) /
        Real.exp (t * ((n : ℝ) * ε)) := by
    intro r
    have hnn := tupleLikelihood_nonneg p n r hp.1
    split_ifs with h
    · apply (le_div_iff₀ (Real.exp_pos _)).mpr
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.le)) hnn
    · positivity
  unfold eventProb
  calc
    _ ≤ ∑ r : Fin n → W, tupleLikelihood p n r *
        Real.exp (t * ∑ i, X (r i)) / Real.exp (t * ((n : ℝ) * ε)) :=
      Finset.sum_le_sum (fun r _ => hterm r)
    _ = (∑ w, p w * Real.exp (t * X w))^n /
        Real.exp (t * ((n : ℝ) * ε)) := by rw [← Finset.sum_div, tuple_mgf]
    _ ≤ (Real.exp (t^2/8))^n / Real.exp (t * ((n : ℝ) * ε)) := by
      apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
      apply pow_le_pow_left₀
      · exact Finset.sum_nonneg (fun w _ => mul_nonneg (hp.1 w) (Real.exp_pos _).le)
      · exact mgf_bound p X hp a hX hmean t ht
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      dsimp [t]
      ring

#print axioms mgf_bound
#print axioms eventProb_sum_ge

end AssemblyP1.FiniteCategoricalHoeffding
