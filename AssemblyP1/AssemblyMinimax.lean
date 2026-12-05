import AssemblyP1.SparseAssemblyRecovery

namespace AssemblyP1.AssemblyMinimax
open Finset FiniteReadRecovery
open scoped Classical BigOperators

variable {W : Type*} [Fintype W]

theorem tuple_pmf (p : W → ℝ) (hp : IsPmf p) (n : ℕ) :
    IsPmf (tupleLikelihood p n) := by
  constructor
  · exact fun t => tupleLikelihood_nonneg p n t hp.1
  · rw [sum_tupleLikelihood,hp.2,one_pow]

theorem tuple_affinity (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q) (n : ℕ) :
    hellinger (tupleLikelihood p n) (tupleLikelihood q n) = (hellinger p q)^n := by
  unfold hellinger
  have he (t : Fin n → W) : Real.sqrt (tupleLikelihood p n t * tupleLikelihood q n t) =
      tupleLikelihood (fun w => Real.sqrt (p w*q w)) n t := by
    unfold tupleLikelihood
    rw [← Finset.prod_mul_distrib]
    exact Real.sqrt_prod Finset.univ (fun i _ => mul_nonneg (hp.1 (t i)) (hq.1 (t i)))
  simp_rw [he]
  exact sum_tupleLikelihood _ n

/-- Lower bound on the sum of the risks of an arbitrary randomized binary test.
The function f is its probability of choosing the first hypothesis. -/
theorem binary_risk (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (f : W → ℝ) (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1) :
    (hellinger p q)^2/2 ≤ ∑ w, (p w*(1-f w)+q w*f w) := by
  let a := fun w => Real.sqrt (min (p w) (q w))
  let b := fun w => Real.sqrt (max (p w) (q w))
  have ha (w : W) : 0 ≤ min (p w) (q w) := le_min (hp.1 w) (hq.1 w)
  have hb (w : W) : 0 ≤ max (p w) (q w) := (hp.1 w).trans (le_max_left _ _)
  have hab (w : W) : a w*b w = Real.sqrt (p w*q w) := by
    dsimp [a,b]
    rw [← Real.sqrt_mul (ha w)]
    congr 1
    rcases le_total (p w) (q w) with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,mul_comm]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp_rw [hab] at hc
  have ha2 : (∑ w, a w^2) = ∑ w, min (p w) (q w) := by
    dsimp [a]
    simp_rw [Real.sq_sqrt (ha _)]
  have hb2 : (∑ w, b w^2) ≤ 2 := by
    dsimp [b]
    simp_rw [Real.sq_sqrt (hb _)]
    calc
      _ ≤ ∑ w, (p w+q w) := Finset.sum_le_sum fun w _ => max_le
        (by linarith [hq.1 w]) (by linarith [hp.1 w])
      _ = 2 := by rw [Finset.sum_add_distrib,hp.2,hq.2]; norm_num
  have hm : (∑ w, min (p w) (q w)) ≤ ∑ w, (p w*(1-f w)+q w*f w) := by
    apply Finset.sum_le_sum
    intro w _
    rcases le_total (p w) (q w) with h|h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (hf w).1]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hf w).2)]
  rw [ha2] at hc
  unfold hellinger
  have hnn : 0 ≤ ∑ w, min (p w) (q w) := Finset.sum_nonneg fun w _ => ha w
  linarith [hc.trans (mul_le_mul_of_nonneg_left hb2 hnn)]

theorem iid_binary_risk (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (n : ℕ) (f : (Fin n → W) → ℝ) (hf : ∀ t, 0≤f t ∧ f t≤1) :
    (hellinger p q)^(2*n)/4 ≤
      max (∑ t, tupleLikelihood p n t*(1-f t)) (∑ t, tupleLikelihood q n t*f t) := by
  have h := binary_risk _ _ (tuple_pmf p hp n) (tuple_pmf q hq n) f hf
  rw [tuple_affinity p q hp hq n,← pow_mul,Nat.mul_comm n 2,Finset.sum_add_distrib] at h
  linarith [le_max_left (∑ t, tupleLikelihood p n t*(1-f t)) (∑ t, tupleLikelihood q n t*f t),
    le_max_right (∑ t, tupleLikelihood p n t*(1-f t)) (∑ t, tupleLikelihood q n t*f t)]

#print axioms iid_binary_risk

/-- Hellinger affinity cannot decrease when both laws pass through the
same stochastic channel. -/
theorem channel_affinity {Y : Type*} [Fintype Y] (p q : W → ℝ)
    (hp : IsPmf p) (hq : IsPmf q) (K : W → Y → ℝ)
    (hK : ∀ w, IsPmf (K w)) :
    hellinger p q ≤ hellinger (fun y => ∑ w, p w*K w y)
      (fun y => ∑ w, q w*K w y) := by
  have hc (y : Y) :
      (∑ w, Real.sqrt (p w*q w)*K w y) ≤
        Real.sqrt ((∑ w, p w*K w y)*(∑ w, q w*K w y)) := by
    let a := fun w => Real.sqrt (p w*K w y)
    let b := fun w => Real.sqrt (q w*K w y)
    have hab (w : W) : a w*b w = Real.sqrt (p w*q w)*K w y := by
      dsimp [a,b]
      rw [← Real.sqrt_mul (mul_nonneg (hp.1 w) ((hK w).1 y))]
      rw [show p w*K w y*(q w*K w y) = (p w*q w)*(K w y)^2 by ring]
      rw [Real.sqrt_mul (mul_nonneg (hp.1 w) (hq.1 w)),Real.sqrt_sq ((hK w).1 y)]
    have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    simp_rw [hab] at hs
    have ha : (∑ w, a w^2) = ∑ w, p w*K w y := by
      dsimp [a]
      simp_rw [Real.sq_sqrt (mul_nonneg (hp.1 _) ((hK _).1 y))]
    have hb : (∑ w, b w^2) = ∑ w, q w*K w y := by
      dsimp [b]
      simp_rw [Real.sq_sqrt (mul_nonneg (hq.1 _) ((hK _).1 y))]
    rw [ha,hb] at hs
    have hn : 0 ≤ (∑ w, p w*K w y)*(∑ w, q w*K w y) :=
      mul_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (hp.1 w) ((hK w).1 y))
        (Finset.sum_nonneg fun w _ => mul_nonneg (hq.1 w) ((hK w).1 y))
    nlinarith [Real.sq_sqrt hn,Real.sqrt_nonneg ((∑ w, p w*K w y)*(∑ w, q w*K w y))]
  unfold hellinger
  calc
    _ = ∑ y, ∑ w, Real.sqrt (p w*q w)*K w y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.mul_sum,(hK w).2,mul_one]
    _ ≤ _ := Finset.sum_le_sum fun y _ => hc y

#print axioms channel_affinity

end AssemblyP1.AssemblyMinimax

