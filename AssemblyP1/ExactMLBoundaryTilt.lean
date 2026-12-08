import AssemblyP1.ExactMLTiltFormula
import AssemblyP1.TiltConcentration

/-! The positive-drift boundary has matching exponential-order bounds
with no interior polynomial loss. -/
namespace AssemblyP1.ExactMLBoundaryTilt
open FiniteReadRecovery OneSidedExactRate OneSidedMomentBound OneSidedTilt
open ExactMLTiltFormula TiltConcentration Filter Finset
open scoped BigOperators Classical Topology
variable {W : Type*} [Fintype W]

theorem positive_drift_boundary_bounds (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hfav : ∃ w, 0 < p w ∧ p w < q w)
    (hμ : 0 < mean p q 0) :
    ∀ᶠ n : ℕ in atTop,
      (1/2:ℝ) * (optimalMoment p q)^n ≤ pairError p q n ∧
      pairError p q n ≤ (optimalMoment p q)^n := by
  classical
  obtain ⟨w,hw,hwq⟩ := hfav
  have hfav : ∃ w, 0 < p w ∧ p w < q w := ⟨w,hw,hwq⟩
  have hM := M_pos p q ⟨w,hw,hw.trans hwq⟩ 0
  have hder0 : 0 < M' p q 0 := (div_pos_iff.mp hμ).resolve_right
    (fun h => not_lt_of_ge hM.le h.2) |>.1
  obtain ⟨t,ht,hmin,hder⟩ := exists_minimizer p q hfav
  have hz : t=0 := by
    by_contra hn
    have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hn)
    have hd := (M'_strictMono p q hfav) ht'
    have hzero : M' p q t = 0 := (mul_eq_zero.mp hder).resolve_left hn
    linarith
  have hb : optimalMoment p q = M p q 0 := by
    simpa [hz] using optimal_eq_minimizer p q hp hq t ht hmin
  let μ := mean p q 0
  have hhalf := typical_eventually_half (tilted p q 0) (logRatio p q)
    (tilted_pmf p q 0 hM) μ (μ/2) (tilted_mean p q 0) (by dsimp [μ]; linarith)
  filter_upwards [hhalf,eventually_gt_atTop (0:ℕ)] with n hn hnpos
  have he : pairError p q n = (M p q 0)^n *
      eventProb (tilted p q 0) n (fun r => 0 ≤ ∑ i : Fin n, logRatio p q (r i)) := by
    rw [pair_error_tilt_exact p q hp hq 0 hM n]
    congr 1
    unfold eventProb
    simp
  have hm : eventProb (tilted p q 0) n (Typical (logRatio p q) μ (μ/2) n) ≤
      eventProb (tilted p q 0) n (fun r => 0 ≤ ∑ i : Fin n, logRatio p q (r i)) := by
    apply ExactMLFiniteRisk.positive_event_mono _ _ _ _ (tilted_pmf p q 0 hM).1
    intro r _ hr
    have h := (abs_lt.mp hr).1
    have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
    have hμ' : 0 < μ := hμ
    nlinarith [mul_pos hnR hμ']
  constructor
  · rw [he,hb,mul_comm (1/2:ℝ)]
    exact mul_le_mul_of_nonneg_left (hn.trans hm) (pow_nonneg hM.le _)
  · exact pairwise_optimal_bound p q hp hq n hnpos

#print axioms positive_drift_boundary_bounds
end AssemblyP1.ExactMLBoundaryTilt
