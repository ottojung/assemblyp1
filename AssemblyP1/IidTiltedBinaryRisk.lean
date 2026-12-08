import AssemblyP1.TiltedBinaryRisk
import AssemblyP1.AssemblyMinimax

/-! The iid form of the tilted risk bound, with an explicit first- and
second-moment correction. This uses the same finite tuple experiment as
the existing assembly recovery results and allows zero-probability
coordinates. -/
namespace AssemblyP1.TiltedBinaryRisk

open Finset FiniteReadRecovery FiniteBoundedDifferences
open scoped Classical BigOperators

variable {W : Type*} [Fintype W]

theorem tilt_isPmf (p q : W → ℝ) (hpq : 0 < hellinger p q) :
    IsPmf (tilt p q) :=
  ⟨tilt_nonneg p q hpq, tilt_sum p q hpq⟩

theorem iid_tilt_eq (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (n : ℕ) :
    tilt (tupleLikelihood p n) (tupleLikelihood q n) =
      tupleLikelihood (tilt p q) n := by
  funext t
  unfold tilt
  rw [AssemblyMinimax.tuple_affinity p q hp hq n]
  unfold tupleLikelihood
  rw [← Finset.prod_mul_distrib, Real.sqrt_prod _ (fun i _ =>
    mul_nonneg (hp.1 (t i)) (hq.1 (t i))),
    Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

noncomputable def logRatio (p q : W → ℝ) (w : W) : ℝ :=
  Real.log (q w) - Real.log (p w)

/-- Log-ratios add on the positive product support. Outside that
support the tilt weight is zero, so no positivity premise on every
read type is necessary. -/
theorem iid_tilt_abs_logRatio (p q : W → ℝ) (hp : IsPmf p)
    (hq : IsPmf q) (n : ℕ) :
    (∑ t, tilt (tupleLikelihood p n) (tupleLikelihood q n) t *
      |logRatio (tupleLikelihood p n) (tupleLikelihood q n) t|) =
    avg (tilt p q) n (fun t => |∑ i, logRatio p q (t i)|) := by
  rw [iid_tilt_eq p q hp hq n]
  unfold avg
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : ∀ i : Fin n, p (t i) ≠ 0 ∧ q (t i) ≠ 0
  · congr 2
    unfold logRatio tupleLikelihood
    rw [Real.log_prod (fun i _ => (h i).2),
      Real.log_prod (fun i _ => (h i).1), Finset.sum_sub_distrib]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : tilt p q (t i) = 0 := by
      rcases not_and_or.mp hi with hpa | hqa
      · simp [tilt, not_ne_iff.mp hpa]
      · simp [tilt, not_ne_iff.mp hqa]
    have ht : tupleLikelihood (tilt p q) n t = 0 := by
      unfold tupleLikelihood
      exact Finset.prod_eq_zero (Finset.mem_univ i) hz
    rw [ht, zero_mul, zero_mul]

/-- An absolute first moment is bounded by the square root of the
second moment, in the finite iid experiment. -/
theorem avg_abs_le_sqrt_second (p : W → ℝ) (hp : IsPmf p)
    (n : ℕ) (f : (Fin n → W) → ℝ) :
    avg p n (fun t => |f t|) ≤ Real.sqrt (avg p n (fun t => (f t)^2)) := by
  let a := fun t : Fin n → W => Real.sqrt (tupleLikelihood p n t)
  let b := fun t : Fin n → W => a t * |f t|
  have ha : ∑ t, (a t)^2 = 1 := by
    dsimp [a]
    simp_rw [Real.sq_sqrt (tupleLikelihood_nonneg p n _ hp.1)]
    rw [sum_tupleLikelihood, hp.2, one_pow]
  have hb : ∑ t, (b t)^2 = avg p n (fun t => (f t)^2) := by
    unfold avg
    apply Finset.sum_congr rfl
    intro t _
    dsimp [b,a]
    rw [mul_pow, Real.sq_sqrt (tupleLikelihood_nonneg p n _ hp.1), sq_abs]
  have hab : ∑ t, a t*b t = avg p n (fun t => |f t|) := by
    unfold avg
    apply Finset.sum_congr rfl
    intro t _
    dsimp [a,b]
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (tupleLikelihood_nonneg p n _ hp.1)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [hab,ha,hb,one_mul] at h
  have h2 : 0 ≤ avg p n (fun t => (f t)^2) :=
    Finset.sum_nonneg (fun t _ => mul_nonneg
      (tupleLikelihood_nonneg p n t hp.1) (sq_nonneg _))
  nlinarith [Real.sq_sqrt h2, Real.sqrt_nonneg (avg p n (fun t => (f t)^2))]

noncomputable def mean (p z : W → ℝ) : ℝ :=
  ∑ w, p w*z w

noncomputable def variance (p z : W → ℝ) : ℝ :=
  ∑ w, p w*(z w-mean p z)^2

/-- The expectation of the absolute iid sum is controlled by its
drift and standard deviation. -/
theorem avg_abs_sum_le (p z : W → ℝ) (hp : IsPmf p) (n : ℕ) :
    avg p n (fun t => |∑ i, z (t i)|) ≤
      (n:ℝ)*|mean p z| + Real.sqrt ((n:ℝ)*variance p z) := by
  let X := fun w => z w-mean p z
  have hm : ∑ w, p w*X w = 0 := by
    dsimp [X]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
    simp [mean]
  have hdecomp (t : Fin n → W) : (∑ i, z (t i)) =
      (n:ℝ)*mean p z + ∑ i, X (t i) := by
    dsimp [X]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hbound : avg p n (fun t => |∑ i, z (t i)|) ≤
      avg p n (fun t => (n:ℝ)*|mean p z| + |∑ i, X (t i)|) := by
    apply avg_le p hp
    intro t
    rw [hdecomp]
    have h := abs_add_le ((n:ℝ)*mean p z) (∑ i, X (t i))
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n)] at h
    exact h
  rw [avg_add, avg_const p hp] at hbound
  have hc := avg_abs_le_sqrt_second p hp n (fun t => ∑ i, X (t i))
  rw [FiniteVectorConcentration.centered_sum_second_moment p X hp hm] at hc
  exact hbound.trans (add_le_add_right hc _)

/-- Sharp-affinity iid testing bound, for arbitrary randomized
decision rules and all sample counts. The correction uses the drift
and variance under the normalized square-root tilted read law. -/
theorem iid_tilted_binary_risk (p q : W → ℝ) (hp : IsPmf p)
    (hq : IsPmf q) (hpq : 0 < hellinger p q)
    (n : ℕ) (f : (Fin n → W) → ℝ)
    (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    (hellinger p q)^n * Real.exp
      (-((n:ℝ)*|mean (tilt p q) (logRatio p q)| +
         Real.sqrt ((n:ℝ)*variance (tilt p q) (logRatio p q)))/2) / 2 ≤
      max (∑ t, tupleLikelihood p n t*(1-f t))
        (∑ t, tupleLikelihood q n t*f t) := by
  have hpos : 0 < hellinger (tupleLikelihood p n) (tupleLikelihood q n) := by
    rw [AssemblyMinimax.tuple_affinity p q hp hq n]
    exact pow_pos hpq n
  have h := tilted_binary_risk _ _ (AssemblyMinimax.tuple_pmf p hp n)
    (AssemblyMinimax.tuple_pmf q hq n) hpos f hf
  change hellinger (tupleLikelihood p n) (tupleLikelihood q n) *
      Real.exp (-(∑ t, tilt (tupleLikelihood p n) (tupleLikelihood q n) t *
        |logRatio (tupleLikelihood p n) (tupleLikelihood q n) t|)/2) / 2 ≤ _ at h
  rw [AssemblyMinimax.tuple_affinity p q hp hq n,
    iid_tilt_abs_logRatio p q hp hq n] at h
  have he := avg_abs_sum_le (tilt p q) (logRatio p q) (tilt_isPmf p q hpq) n
  apply le_trans _ h
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hpq.le n)
  apply Real.exp_le_exp.mpr
  linarith

#print axioms iid_tilted_binary_risk

end AssemblyP1.TiltedBinaryRisk
