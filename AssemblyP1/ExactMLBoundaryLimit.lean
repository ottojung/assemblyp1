import AssemblyP1.ExactMLCenteredSign
import AssemblyP1.ExactMLSharpSupport

namespace AssemblyP1.ExactMLBoundaryLimit
open FiniteReadRecovery OneSidedMomentBound OneSidedTilt OneSidedExactRate
open ExactMLSharpSupport ExactMLTiltFormula FiniteCategoricalHoeffding Filter Finset
open scoped Classical BigOperators Topology
variable {W : Type} [Fintype W]

theorem positive_sign_limit (p X : W → ℝ) (hp : IsPmf p)
    (μ : ℝ) (hμ : 0 < μ) (hm : ∑ w, p w*X w = μ) :
    Tendsto (fun n : ℕ => eventProb p n (fun r => 0 ≤ ∑ i, X (r i))) atTop (𝓝 1) := by
  classical
  let B : ℝ := 1+∑ w, |X w-μ|
  have hB : 0 < B := by
    dsimp [B]
    have h : 0 ≤ ∑ w, |X w-μ| := sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  let Z : W → ℝ := fun w => (μ-X w)/(2*B)
  let δ : ℝ := μ/(2*B)
  have hδ : 0 < δ := div_pos hμ (by positivity)
  have hZ (w : W) : -(1:ℝ)/2 ≤ Z w ∧ Z w ≤ -(1:ℝ)/2+1 := by
    have h := single_le_sum (f:=fun w => |X w-μ|) (fun _ _ => abs_nonneg _) (mem_univ w)
    have hb : |X w-μ| ≤ B := by dsimp [B]; linarith
    obtain ⟨hl,hu⟩ := abs_le.mp hb
    dsimp [Z]
    constructor
    · apply (le_div_iff₀ (by positivity : 0 < 2*B)).2
      linarith
    · apply (div_le_iff₀ (by positivity : 0 < 2*B)).2
      linarith
  have hmZ : ∑ w, p w*Z w = 0 := by
    dsimp [Z]
    simp_rw [← mul_div_assoc]
    rw [← sum_div]
    simp [mul_sub,sum_sub_distrib,← sum_mul,hp.2,hm]
  have hz (n : ℕ) := eventProb_sum_ge p Z hp (-1/2) hZ hmZ n δ hδ
  have hcover (n : ℕ) : 1 ≤ eventProb p n (fun r => 0 ≤ ∑ i, X (r i)) +
        eventProb p n (fun r => (n:ℝ)*δ ≤ ∑ i, Z (r i)) := by
    rw [← eventProb_univ p n hp]
    unfold eventProb
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro r _
    simp only [ite_true]
    have hp0 := tupleLikelihood_nonneg p n r hp.1
    by_cases hs : 0 ≤ ∑ i, X (r i)
    · simp only [hs,ite_true]
      split_ifs <;> linarith
    · have h : (n:ℝ)*δ ≤ ∑ i, Z (r i) := by
        have he : (∑ i, Z (r i)) = ((n:ℝ)*μ-(∑ i, X (r i)))/(2*B) := by
          simp [Z,← sum_div,sum_sub_distrib]
        rw [he]
        dsimp [δ]
        rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity : 0 < 2*B)]
        linarith
      simp [hs,h]
  have hu (n : ℕ) : eventProb p n (fun r => 0 ≤ ∑ i, X (r i)) ≤ 1 := by
    rw [← eventProb_univ p n hp]
    exact ExactMLFiniteRisk.positive_event_mono _ _ _ _ hp.1 (fun _ _ _ => trivial)
  let a : ℝ := Real.exp (-2*δ^2)
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a < 1 := by
    dsimp [a]
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hl (n : ℕ) : 1-a^n ≤ eventProb p n (fun r => 0 ≤ ∑ i, X (r i)) := by
    have he : Real.exp (-2*(n:ℝ)*δ^2) = a^n := by
      dsimp [a]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hh := hz n
    rw [he] at hh
    linarith [hcover n]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1))
    tendsto_const_nhds hl hu

theorem boundary_tilt_exact (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hf : Favorable p q) (hm : 0 ≤ mean p q 0) (n : ℕ) :
    pairError p q n / (optimalMoment p q)^n =
      eventProb (tilted p q 0) n (fun r => 0 ≤ ∑ i : Fin n, logRatio p q (r i)) := by
  obtain ⟨hM,hopt⟩ := nonnegative_drift_base p q hp hq hf hm
  rw [pair_error_tilt_exact p q hp hq 0 hM n,hopt]
  have he : (∑ r : Fin n → W, if 0 ≤ ∑ i : Fin n, logRatio p q (r i) then
      tupleLikelihood (tilted p q 0) n r * Real.exp (-0 * ∑ i : Fin n, logRatio p q (r i))
      else 0) = eventProb (tilted p q 0) n (fun r => 0 ≤ ∑ i : Fin n, logRatio p q (r i)) := by
    unfold eventProb
    simp
  rw [he]
  exact mul_div_cancel_left₀ _ (pow_ne_zero n hM.ne')

theorem zero_drift_limit (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hf : Favorable p q) (hm : mean p q 0 = 0) :
    Tendsto (fun n : ℕ => pairError p q n / (optimalMoment p q)^n) atTop (𝓝 (1/2:ℝ)) := by
  have hM := (nonnegative_drift_base p q hp hq hf (by rw [hm])).1
  have hz : ∃ w, 0 < tilted p q 0 w ∧ logRatio p q w ≠ 0 := by
    obtain ⟨w,hw,hq'⟩ := hf
    exact ⟨w,(tilt_pos_iff p q 0 hM w).mpr ⟨hw,hw.trans hq'⟩,
      (Real.log_pos ((one_lt_div hw).mpr hq')).ne'⟩
  simpa only [boundary_tilt_exact p q hp hq hf (show 0 ≤ mean p q 0 by rw [hm])]
    using (ExactMLCenteredSign.centered_sign_limit (tilted p q 0) (logRatio p q)
      (tilted_pmf p q 0 hM) ((tilted_mean p q 0).trans hm) hz)

theorem positive_drift_limit (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hf : Favorable p q) (hm : 0 < mean p q 0) :
    Tendsto (fun n : ℕ => pairError p q n / (optimalMoment p q)^n) atTop (𝓝 1) := by
  have hM := (nonnegative_drift_base p q hp hq hf hm.le).1
  simpa only [boundary_tilt_exact p q hp hq hf hm.le] using
    (positive_sign_limit (tilted p q 0) (logRatio p q) (tilted_pmf p q 0 hM)
      (mean p q 0) hm (tilted_mean p q 0))

#print axioms zero_drift_limit
#print axioms positive_drift_limit
end AssemblyP1.ExactMLBoundaryLimit
