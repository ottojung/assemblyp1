import AssemblyP1.OneSidedExactRate
import AssemblyP1.TiltConcentration

/-! The exact exponential base of the one-sided error, including zero masses. -/
namespace AssemblyP1.OneSidedRateLimit
open FiniteReadRecovery OneSidedMomentBound OneSidedExactRate OneSidedTilt TiltConcentration Filter Finset
open scoped Classical BigOperators Topology
variable {W : Type*} [Fintype W]

theorem change_of_measure (p q : W → ℝ) (hp : IsPmf p)
    (t ε : ℝ) (ht : 0 < t) (hε : ε < mean p q t) (hM : 0 < M p q t)
    (n : ℕ) (hn : 0 < n) :
    eventProb (tilted p q t) n (Typical (logRatio p q) (mean p q t) ε n) *
      (M p q t * Real.exp (-t*(mean p q t+ε)))^n ≤ pairError p q n := by
  unfold eventProb pairError
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro r _
  have hp0 := tupleLikelihood_nonneg p n r hp.1
  by_cases hT : Typical (logRatio p q) (mean p q t) ε n r
  · rw [ite_eq_left hT]
    by_cases hz : tupleLikelihood (tilted p q t) n r = 0
    · simp only [hz,zero_mul]; split_ifs <;> positivity
    · have hc (i : Fin n) : 0 < p (r i) ∧ 0 < q (r i) := by
        by_contra h
        have he : tilted p q t (r i) = 0 := by simp [tilted,term,h]
        exact hz (prod_eq_zero (mem_univ i) he)
      have hpp : 0 < tupleLikelihood p n r := prod_pos (fun i _ => (hc i).1)
      have hab := abs_lt.mp hT
      have hnR : (0:ℝ)<n := by exact_mod_cast hn
      have hl : 0 ≤ ∑ i, logRatio p q (r i) := by
        nlinarith [mul_pos hnR (sub_pos.mpr hε),hab.1]
      have hu : ∑ i, logRatio p q (r i) ≤ (n:ℝ)*(mean p q t+ε) := by nlinarith [hab.2]
      have hratio : Real.exp (∑ i, logRatio p q (r i)) =
          tupleLikelihood q n r / tupleLikelihood p n r := by
        rw [Real.exp_sum]
        unfold tupleLikelihood
        rw [← prod_div_distrib]
        apply prod_congr rfl
        intro i _
        exact Real.exp_log (div_pos (hc i).2 (hc i).1)
      have hr : tupleLikelihood p n r ≤ tupleLikelihood q n r := by
        have he : 1 ≤ Real.exp (∑ i, logRatio p q (r i)) := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr hl
        rw [hratio] at he
        simpa using (le_div_iff₀ hpp).mp he
      rw [ite_eq_left hr]
      have htilt : tupleLikelihood (tilted p q t) n r =
          tupleLikelihood p n r * Real.exp (t*∑ i, logRatio p q (r i)) / (M p q t)^n := by
        unfold tupleLikelihood tilted
        rw [prod_div_distrib]
        congr 1
        · have hterm (i : Fin n) : term p q (r i) t = p (r i)*Real.exp (t*logRatio p q (r i)) := by simp [term,hc i]
          simp_rw [hterm]
          rw [prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]
        · simp
      rw [htilt,mul_pow,← Real.exp_nat_mul]
      have he : Real.exp (t*∑ i, logRatio p q (r i)) *
          Real.exp ((n:ℝ)*(-t*(mean p q t+ε))) ≤ 1 := by
        rw [← Real.exp_add,← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hu ht.le]
      have hMn : (M p q t)^n ≠ 0 := pow_ne_zero _ hM.ne'
      calc
        _ = tupleLikelihood p n r * (Real.exp (t*∑ i, logRatio p q (r i)) *
            Real.exp ((n:ℝ)*(-t*(mean p q t+ε)))) := by field_simp
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left he hp0
  · rw [ite_eq_right hT,zero_mul]
    split_ifs <;> positivity

theorem eventual_lower (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (h : ∃ w, 0 < p w ∧ p w < q w) (b : ℝ) (hb : 0 ≤ b)
    (hb' : b < optimalMoment p q) :
    ∀ᶠ n : ℕ in atTop, b^n ≤ pairError p q n := by
  obtain ⟨t,ε,ht,hε,hεμ,hM,ha⟩ := exists_good_tilt p q hp hq h b hb'
  let a := M p q t * Real.exp (-t*(mean p q t+ε))
  have ha0 : 0 < a := hb.trans_lt ha
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb ha0.le) ((div_lt_one ha0).2 ha)
  have hh := typical_eventually_half (tilted p q t) (logRatio p q)
    (tilted_pmf p q t hM) (mean p q t) ε (tilted_mean p q t) hε
  filter_upwards [hh,hlim.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),eventually_gt_atTop (0:ℕ)] with n htyp hpow hn
  rw [div_pow] at hpow
  have hbn := (div_lt_iff₀ (pow_pos ha0 n)).mp hpow
  exact hbn.le.trans ((mul_le_mul_of_nonneg_right htyp (pow_nonneg ha0.le n)).trans
    (change_of_measure p q hp t ε ht hεμ hM n hn))

theorem root_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    (x^n)^(1/(n:ℝ)) = x := by
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Real.rpow_natCast,← Real.rpow_mul hx,mul_one_div,div_self hnR,Real.rpow_one]

/-- Exact root limit, with zero base representing an infinite log rate. -/
theorem exact_base_limit (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q) :
    Tendsto (fun n : ℕ => (pairError p q n)^(1/(n:ℝ))) atTop (𝓝 (optimalMoment p q)) := by
  have hopt := optimalMoment_nonneg p q hp hq
  by_cases h : ∃ w, 0 < p w ∧ p w < q w
  · apply tendsto_order.mpr
    constructor
    · intro b hb
      by_cases hb0 : b < 0
      · filter_upwards with n
        exact hb0.trans_le (Real.rpow_nonneg (pairError_nonneg p q hp n) _)
      · let c := (b+optimalMoment p q)/2
        have hc : 0 ≤ c := by dsimp [c]; linarith
        have hbc : b < c := by dsimp [c]; linarith
        have hco : c < optimalMoment p q := by dsimp [c]; linarith
        filter_upwards [eventual_lower p q hp hq h c hc hco,eventually_gt_atTop (0:ℕ)] with n hl hn
        have he := Real.rpow_le_rpow (pow_nonneg hc n) hl (by positivity : 0 ≤ 1/(n:ℝ))
        rw [root_pow c hc n hn] at he
        exact hbc.trans_le he
    · intro b hb
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have he := Real.rpow_le_rpow (pairError_nonneg p q hp n)
        (pairwise_optimal_bound p q hp hq n hn) (by positivity : 0 ≤ 1/(n:ℝ))
      rw [root_pow _ hopt n hn] at he
      exact he.trans_lt hb
  · have hb : ∀ w, 0 < p w → q w ≤ p w := fun w hw => le_of_not_gt (fun hg => h ⟨w,hw,hg⟩)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [boundary_exact p q hp hq hb n,root_pow _ hopt n hn]

/-- A finite nonempty union has the exponential base of a worst pair. -/
theorem family_base_limit (p : W → ℝ) (hp : IsPmf p)
    (C : Finset (W → ℝ)) (hC : ∀ q ∈ C, IsPmf q)
    (q₀ : W → ℝ) (hq₀ : q₀ ∈ C)
    (hmax : ∀ q ∈ C, optimalMoment p q ≤ optimalMoment p q₀) :
    Tendsto (fun n : ℕ => (eventProb p n (wrongEvent p C n))^(1/(n:ℝ)))
      atTop (𝓝 (optimalMoment p q₀)) := by
  let b := optimalMoment p q₀
  have hb : 0 ≤ b := optimalMoment_nonneg p q₀ hp (hC q₀ hq₀)
  have hpair (n : ℕ) : pairError p q₀ n ≤ eventProb p n (wrongEvent p C n) := by
    unfold pairError eventProb
    apply sum_le_sum
    intro r _
    by_cases hr : tupleLikelihood p n r ≤ tupleLikelihood q₀ n r
    · rw [ite_eq_left hr,ite_eq_left (show wrongEvent p C n r from ⟨q₀,hq₀,hr⟩)]
    · rw [ite_eq_right hr]
      split_ifs
      · exact tupleLikelihood_nonneg p n r hp.1
      · rfl
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hlow := (tendsto_order.mp (exact_base_limit p q₀ hp (hC q₀ hq₀))).1 a ha
    filter_upwards [hlow] with n hn
    exact hn.trans_le (Real.rpow_le_rpow (pairError_nonneg p q₀ hp n) (hpair n) (by positivity))
  · intro a ha
    let c := (a+b)/2
    have hc : 0 < c := by dsimp [c]; linarith
    have hbc : b < c := by dsimp [c]; linarith
    have hca : c < a := by dsimp [c]; linarith
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb hc.le) ((div_lt_one hc).mpr hbc)
    have hlim' := hlim.const_mul (C.card : ℝ)
    simp only [mul_zero] at hlim'
    filter_upwards [hlim'.eventually_lt_const (show (0:ℝ)<1 by norm_num),eventually_gt_atTop (0:ℕ)] with n hn hn0
    have hupper : eventProb p n (wrongEvent p C n) ≤ (C.card:ℝ)*b^n := by
      apply (finite_family_optimal_bound p hp C hC n hn0).trans
      calc
        _ ≤ ∑ _q ∈ C, b^n := by
          apply sum_le_sum
          intro q hq
          exact pow_le_pow_left₀ (optimalMoment_nonneg p q hp (hC q hq)) (hmax q hq) n
        _ = _ := by simp
    rw [div_pow,← mul_div_assoc] at hn
    have he : (C.card:ℝ)*b^n ≤ c^n := by
      have hh := (div_lt_iff₀ (pow_pos hc n)).mp hn
      simpa using hh.le
    have hroot := Real.rpow_le_rpow (eventProb_wrong_nonneg p C n hp)
      (hupper.trans he) (by positivity : 0 ≤ 1/(n:ℝ))
    rw [root_pow c hc.le n hn0] at hroot
    exact hroot.trans_lt hca

#print axioms exact_base_limit
#print axioms family_base_limit
end AssemblyP1.OneSidedRateLimit
