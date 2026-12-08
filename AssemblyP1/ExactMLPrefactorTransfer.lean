import AssemblyP1.ExactMLTiltFormula

/-! The finite-sample transfer from local probability estimates to
sharp likelihood-ratio bounds, without assuming an error asymptotic. -/
namespace AssemblyP1.ExactMLPrefactorTransfer

open FiniteReadRecovery OneSidedTilt OneSidedExactRate ExactMLTiltFormula Finset
open scoped BigOperators Classical

variable {W : Type*} [Fintype W]

noncomputable def score (p q : W → ℝ) (n : ℕ) (r : Fin n → W) : ℝ :=
  ∑ i, logRatio p q (r i)

/-- A single fixed-width interval of the tilted score supplies a lower
bound on the true probability of a wrong likelihood tie or win. -/
theorem lower_from_interval (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (t : ℝ) (ht : 0 ≤ t) (hM : 0 < M p q t) (n : ℕ) (h : ℝ) :
    (M p q t)^n * (Real.exp (-t*h) *
      eventProb (tilted p q t) n (fun r => 0 ≤ score p q n r ∧ score p q n r ≤ h))
      ≤ pairError p q n := by
  classical
  rw [pair_error_tilt_exact p q hp hq t hM n]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hM.le _)
  unfold eventProb
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro r _
  have hw := tupleLikelihood_nonneg (tilted p q t) n r (tilted_pmf p q t hM).1
  by_cases ha : 0 ≤ score p q n r
  · by_cases hb : score p q n r ≤ h
    · have he : Real.exp (-t*h) ≤ Real.exp (-t * score p q n r) :=
        Real.exp_le_exp.mpr (by nlinarith)
      simp only [ha, hb, and_self, ↓reduceIte]
      change Real.exp (-t*h) * tupleLikelihood (tilted p q t) n r ≤
        (if 0 ≤ score p q n r then tupleLikelihood (tilted p q t) n r *
          Real.exp (-t * score p q n r) else 0)
      rw [ite_eq_left ha, mul_comm (Real.exp (-t*h))]
      exact mul_le_mul_of_nonneg_left he hw
    · have ha' : 0 ≤ (∑ i : Fin n, logRatio p q (r i)) := ha
      simp only [ha, hb, and_false, ↓reduceIte, mul_zero, ha']
      exact mul_nonneg hw (Real.exp_pos _).le
  · have ha' : ¬ 0 ≤ (∑ i : Fin n, logRatio p q (r i)) := ha
    simp [ha,ha']

/-- Unit-width interval estimates imply an upper bound, with the exact
geometric-series constant. The hypotheses concern only the tilted law. -/
theorem upper_from_intervals (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (t : ℝ) (ht : 0 < t) (hM : 0 < M p q t) (n : ℕ) (C : ℝ)
    (hC : 0 ≤ C)
    (hlocal : ∀ k : ℕ, eventProb (tilted p q t) n
      (fun r => (k:ℝ) ≤ score p q n r ∧ score p q n r < (k:ℝ)+1) ≤ C) :
    pairError p q n ≤ (M p q t)^n * (C / (1-Real.exp (-t))) := by
  classical
  let a := tilted p q t
  let Z := score p q n
  obtain ⟨K, hK⟩ := exists_nat_gt (∑ r : Fin n → W, |Z r|)
  have hbound (r : Fin n → W) : Z r < (K:ℝ) :=
    (le_abs_self _).trans_lt ((single_le_sum (fun s _ => abs_nonneg (Z s))
      (mem_univ r)).trans_lt hK)
  have ha : ∀ w, 0 ≤ a w := (tilted_pmf p q t hM).1
  have he : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  rw [pair_error_tilt_exact p q hp hq t hM n]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hM.le _)
  change (∑ r : Fin n → W, if 0 ≤ Z r then tupleLikelihood a n r *
    Real.exp (-t * Z r) else 0) ≤ _
  calc
    _ ≤ ∑ r : Fin n → W, ∑ k ∈ range K,
        (if (k:ℝ) ≤ Z r ∧ Z r < (k:ℝ)+1 then tupleLikelihood a n r else 0) *
          Real.exp (-t*(k:ℝ)) := by
      apply sum_le_sum
      intro r _
      have hw := tupleLikelihood_nonneg a n r ha
      have hnonneg (j : ℕ) : 0 ≤
          (if (j:ℝ) ≤ Z r ∧ Z r < (j:ℝ)+1 then tupleLikelihood a n r else 0) *
            Real.exp (-t*(j:ℝ)) := by
        apply mul_nonneg _ (Real.exp_pos _).le
        split_ifs
        · exact hw
        · exact le_rfl
      by_cases hz : 0 ≤ Z r
      · let k := ⌊Z r⌋₊
        have hk : k ∈ range K := mem_range.mpr ((Nat.floor_lt hz).mpr (hbound r))
        have hl : (k:ℝ) ≤ Z r := Nat.floor_le hz
        have hu : Z r < (k:ℝ)+1 := Nat.lt_floor_add_one _
        rw [ite_eq_left hz]
        calc
          _ ≤ tupleLikelihood a n r * Real.exp (-t*(k:ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hw
          _ = (if (k:ℝ) ≤ Z r ∧ Z r < (k:ℝ)+1 then tupleLikelihood a n r else 0) *
              Real.exp (-t*(k:ℝ)) := by rw [ite_eq_left ⟨hl,hu⟩]
          _ ≤ _ := single_le_sum (fun j _ => hnonneg j) hk
      · rw [ite_eq_right hz]
        exact sum_nonneg (fun j _ => hnonneg j)
    _ = ∑ k ∈ range K, eventProb a n (fun r => (k:ℝ) ≤ Z r ∧ Z r < (k:ℝ)+1) *
        Real.exp (-t*(k:ℝ)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [eventProb, sum_mul]
    _ ≤ ∑ k ∈ range K, C * Real.exp (-t*(k:ℝ)) := by
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (hlocal k) (Real.exp_pos _).le
    _ = C * ∑ k ∈ range K, (Real.exp (-t))^k := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    _ ≤ C / (1-Real.exp (-t)) := by
      have hs := geom_sum_mul_neg (Real.exp (-t)) K
      apply (le_div_iff₀ he).mpr
      rw [mul_assoc, hs]
      nlinarith [pow_nonneg (Real.exp_pos (-t)).le K]

#print axioms lower_from_interval
#print axioms upper_from_intervals
end AssemblyP1.ExactMLPrefactorTransfer
