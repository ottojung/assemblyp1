import Mathlib

/-! Finite-sample analytic ingredients for unrestricted ML.
These are the score sufficiency and necessary stationarity steps of
the paper's circulation argument, not the probabilistic rate theorem. -/

open scoped BigOperators Topology
open Filter Set

namespace AssemblyP1.UnrestrictedLikelihoodStationarity

/-- The sample product cannot improve when the total relative score
is at most the sample size. No positivity of unobserved types is needed. -/
theorem product_le_of_relative_score {I : Type*} [Fintype I]
    (p q : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 ≤ q i)
    (hscore : ∑ i, q i / p i ≤ (Fintype.card I : ℝ)) :
    ∏ i, q i ≤ ∏ i, p i := by
  classical
  by_cases h : ∃ i, q i = 0
  · obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    exact Finset.prod_nonneg (fun i _ => (hp i).le)
  · have hq' : ∀ i, 0 < q i := fun i =>
      lt_of_le_of_ne (hq i) (Ne.symm (fun hi => h ⟨i, hi⟩))
    apply (Real.log_le_log_iff
      (Finset.prod_pos (fun i _ => hq' i))
      (Finset.prod_pos (fun i _ => hp i))).mp
    rw [Real.log_prod (fun i _ => ne_of_gt (hq' i)),
      Real.log_prod (fun i _ => ne_of_gt (hp i))]
    have hterm : ∀ i, Real.log (q i) - Real.log (p i) ≤ q i / p i - 1 := by
      intro i
      rw [← Real.log_div (ne_of_gt (hq' i)) (ne_of_gt (hp i))]
      exact Real.log_le_sub_one_of_pos (div_pos (hq' i) (hp i))
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
    linarith

/-- The derivative of the log of the sample likelihood along an affine
direction, at zero. This makes no claim yet about which directions are
realizable as circular genomes. -/
theorem affine_log_score_hasDerivAt {I : Type*} [Fintype I]
    (p h : I → ℝ) (hp : ∀ i, 0 < p i) :
    HasDerivAt (fun x : ℝ => ∑ i, Real.log (p i + x * h i))
      (∑ i, h i / p i) 0 := by
  classical
  apply HasDerivAt.fun_sum
  intro i _
  have ha : HasDerivAt (fun x : ℝ => p i + x * h i) (h i) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (p i))
  have hb := (Real.hasDerivAt_log (x := p i) (ne_of_gt (hp i)))
  have hc : HasDerivAt Real.log (p i)⁻¹ (p i + 0 * h i) := by simpa using hb
  convert hc.comp 0 ha using 1 <;> simp [Function.comp_def, div_eq_mul_inv, mul_comm]

/-- At any local log-likelihood maximum in a realizable two-sided
affine direction, the finite-sample directional score vanishes. -/
theorem score_zero_of_localMax {I : Type*} [Fintype I]
    (p h : I → ℝ) (hp : ∀ i, 0 < p i)
    (hm : IsLocalMax (fun x : ℝ => ∑ i, Real.log (p i + x * h i)) 0) :
    ∑ i, h i / p i = 0 :=
  hm.hasDerivAt_eq_zero (affine_log_score_hasDerivAt p h hp)

/-- A local maximum over rational perturbations suffices. The sample
product is a continuous polynomial, so a strictly improving real
perturbation would yield a strictly improving rational perturbation.
This is the analytic bridge required by rational circulation realization. -/
theorem score_zero_of_rational_product_max {I : Type*} [Fintype I]
    (p h : I → ℝ) (hp : ∀ i, 0 < p i)
    (δ : ℝ) (hδ : 0 < δ)
    (hm : ∀ r : ℚ, |(r : ℝ)| < δ →
      (∏ i, (p i + (r : ℝ) * h i)) ≤ ∏ i, p i) :
    ∑ i, h i / p i = 0 := by
  classical
  let F : ℝ → ℝ := fun x => ∏ i, (p i + x * h i)
  have hcont : Continuous F := by
    dsimp [F]
    fun_prop
  have hF0 : F 0 = ∏ i, p i := by simp [F]
  have hreal : ∀ x : ℝ, |x| < δ → F x ≤ F 0 := by
    intro x hx
    by_contra! hn
    let U : Set ℝ := Metric.ball 0 δ ∩ {y | F 0 < F y}
    have ho : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const hcont)
    have hmem : x ∈ U := by
      refine ⟨?_, hn⟩
      simpa [Metric.mem_ball, Real.dist_eq] using hx
    obtain ⟨r, hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho ⟨x, hmem⟩
    have hra : |(r : ℝ)| < δ := by
      have hball : (r : ℝ) ∈ Metric.ball 0 δ := hr.1
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hball
    have hcontra := hm r hra
    rw [← hF0] at hcontra
    exact not_lt_of_ge hcontra hr.2
  have hpos : ∀ᶠ x : ℝ in 𝓝 0, ∀ i, 0 < p i + x * h i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun x : ℝ => p i + x * h i) := by fun_prop
    apply (isOpen_lt continuous_const hc).mem_nhds
    simpa using hp i
  apply score_zero_of_localMax p h hp
  change ∀ᶠ x : ℝ in 𝓝 0,
    (∑ i, Real.log (p i + x * h i)) ≤ ∑ i, Real.log (p i + 0 * h i)
  filter_upwards [hpos, Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx hb
  have hxa : |x| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hb
  have hh := hreal x hxa
  have hxprod : 0 < F x := Finset.prod_pos (fun i _ => hx i)
  have h0prod : 0 < F 0 := by rw [hF0]; exact Finset.prod_pos (fun i _ => hp i)
  have hl := (Real.log_le_log_iff hxprod h0prod).mpr hh
  dsimp [F] at hl
  rw [Real.log_prod (fun i _ => ne_of_gt (hx i)),
      Real.log_prod (fun i _ => by simpa using ne_of_gt (hp i))] at hl
  exact hl

/-- Balanced edge laws annihilate vertex potential differences. -/
theorem balanced_potential_cancellation {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (tail head : E → V) (q : E → ℝ) (φ : V → ℝ)
    (hbal : ∀ v, (∑ e, if tail e = v then q e else 0) =
                  ∑ e, if head e = v then q e else 0) :
    ∑ e, q e * (φ (head e) - φ (tail e)) = 0 := by
  classical
  have hsplit (f : E → V) :
      (∑ e, q e * φ (f e)) =
        ∑ v, (∑ e, if f e = v then q e else 0) * φ v := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit head, hsplit tail]
  simp_rw [hbal]
  exact sub_self _

/-- Sufficient KKT potential certificate, stated directly for the sample
product and arbitrary normalized balanced candidate laws. The zero score
at an unobserved word is built into the empirical count, including off-support
edges. -/
theorem product_le_of_potential_certificate {E V I : Type*}
    [Fintype E] [Fintype V] [Fintype I] [DecidableEq E] [DecidableEq V]
    (tail head : E → V) (p q : E → ℝ) (t : I → E) (φ : V → ℝ)
    (hp : ∀ i, 0 < p (t i)) (hq : ∀ e, 0 ≤ q e)
    (hqm : ∑ e, q e = 1)
    (hbal : ∀ v, (∑ e, if tail e = v then q e else 0) =
                  ∑ e, if head e = v then q e else 0)
    (hcert : ∀ e, (∑ i, if t i = e then (1 : ℝ) else 0) / p e ≤
      (Fintype.card I : ℝ) - (φ (head e) - φ (tail e))) :
    ∏ i, q (t i) ≤ ∏ i, p (t i) := by
  classical
  apply product_le_of_relative_score (fun i => p (t i)) (fun i => q (t i)) hp
    (fun i => hq (t i))
  have hs : (∑ i, q (t i) / p (t i)) =
      ∑ e, q e * ((∑ i, if t i = e then (1 : ℝ) else 0) / p e) := by
    calc
      _ = ∑ i, ∑ e, if t i = e then q e / p e else 0 := by simp
      _ = ∑ e, ∑ i, if t i = e then q e / p e else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
  rw [hs]
  calc
    _ ≤ ∑ e, q e * ((Fintype.card I : ℝ) -
        (φ (head e) - φ (tail e))) :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hcert e) (hq e))
    _ = (Fintype.card I : ℝ) := by
      rw [show (∑ e, q e * ((Fintype.card I : ℝ) -
          (φ (head e) - φ (tail e)))) =
          (∑ e, q e * (Fintype.card I : ℝ)) -
            ∑ e, q e * (φ (head e) - φ (tail e)) by
        simp only [mul_sub, Finset.sum_sub_distrib]]
      rw [← Finset.sum_mul, hqm, one_mul,
        balanced_potential_cancellation tail head q φ hbal, sub_zero]

/-- A finite nonnegative rational vector has a common positive natural
denominator. This clears denominators of rational flow perturbations. -/
theorem clear_nonnegative_rational_denominators {E : Type*} [Fintype E]
    (q : E → ℚ) (hq : ∀ e, 0 ≤ q e) :
    ∃ (N : ℕ) (c : E → ℕ), 0 < N ∧ ∀ e, (c e : ℚ) = N * q e := by
  classical
  let N := ∏ e, (q e).den
  have hN : 0 < N := Finset.prod_pos (fun e _ => Rat.den_pos (q e))
  have hdiv : ∀ e, (q e).den ∣ N :=
    fun e => Finset.dvd_prod_of_mem (fun e => (q e).den) (Finset.mem_univ e)
  let c : E → ℕ := fun e => (N / (q e).den) * (q e).num.toNat
  refine ⟨N, c, hN, fun e => ?_⟩
  have hnum : 0 ≤ (q e).num := Rat.num_nonneg.mpr (hq e)
  have hc : ((q e).num.toNat : ℚ) = ((q e).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have hd : ((q e).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos (q e)).ne'
  have hmul : (N / (q e).den) * (q e).den = N := Nat.div_mul_cancel (hdiv e)
  have hmulQ : ((N / (q e).den : ℕ) : ℚ) * (q e).den = N := by exact_mod_cast hmul
  calc
    (c e : ℚ) = ((N / (q e).den : ℕ) : ℚ) * (q e).num := by
      simp only [c, Nat.cast_mul, hc]
    _ = ((N : ℚ) / (q e).den) * (q e).num := by
      rw [← hmulQ]
      field_simp
    _ = (N : ℚ) * ((q e).num / (q e).den) := by ring
    _ = N * q e := congrArg (fun x : ℚ => (N : ℚ) * x) (Rat.num_div_den (q e))

/-- Clearing denominators preserves support, normalization (as integer
total N) and the complete incoming/outgoing balance equations. -/
theorem clear_balanced_rational_law {E V : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (q : E → ℚ) (hq : ∀ e, 0 ≤ q e)
    (hmass : ∑ e, q e = 1)
    (hbal : ∀ v, (∑ e, if tail e = v then q e else 0) =
      ∑ e, if head e = v then q e else 0) :
    ∃ (N : ℕ) (c : E → ℕ), 0 < N ∧
      (∀ e, (c e : ℚ) = N * q e) ∧
      (∑ e, c e = N) ∧
      (∀ e, 0 < c e ↔ 0 < q e) ∧
      (∀ v, (∑ e, if tail e = v then c e else 0) =
        ∑ e, if head e = v then c e else 0) := by
  classical
  obtain ⟨N,c,hN,hc⟩ := clear_nonnegative_rational_denominators q hq
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  refine ⟨N,c,hN,hc,?_,?_,?_⟩
  · have hsum : (∑ e, (c e : ℚ)) = N := by
      simp_rw [hc]
      rw [← Finset.mul_sum, hmass, mul_one]
    exact_mod_cast hsum
  · intro e
    rw [← Nat.cast_pos (α := ℚ), hc]
    exact mul_pos_iff_of_pos_left hNq
  · intro v
    have hsum (f : E → V) :
        (∑ e, if f e = v then (c e : ℚ) else 0) =
          (N : ℚ) * (∑ e, if f e = v then q e else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp [hc]
    have hh : (∑ e, if tail e = v then (c e : ℚ) else 0) =
        ∑ e, if head e = v then (c e : ℚ) else 0 := by
      rw [hsum tail, hsum head, hbal v]
    exact_mod_cast hh

#print axioms product_le_of_relative_score
#print axioms score_zero_of_localMax
#print axioms score_zero_of_rational_product_max
#print axioms product_le_of_potential_certificate
#print axioms clear_nonnegative_rational_denominators
#print axioms clear_balanced_rational_law

end AssemblyP1.UnrestrictedLikelihoodStationarity
