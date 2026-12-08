import AssemblyP1.DirectSpectrumRecovery

/-! Empirical categorical divergence concentration without a type-counting
factor. The scalar divergence is the Poisson log-likelihood excess; a binomial
count has an exponential moment bounded by that of the corresponding Poisson
variable. All probabilities use the project's finite iid model. -/
namespace AssemblyP1.EmpiricalDivergence

open Finset FiniteReadRecovery DirectSpectrumRecovery
open scoped Classical BigOperators

variable {W : Type*} [Fintype W]

noncomputable def scalarKL (x p : ℝ) : ℝ :=
  x * (Real.log x - Real.log p) - x + p

/-- On the supported domain, scalar KL dominates the squared square-root
distance, even when the empirical coordinate is zero. -/
theorem scalarKL_ge_sqrt_gap (x p : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hs : 0 < x → 0 < p) :
    (Real.sqrt x - Real.sqrt p)^2 ≤ scalarKL x p := by
  by_cases hz : x = 0
  · subst x
    simp [scalarKL, Real.sq_sqrt hp]
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  have hp' := hs hx'
  have h := Real.log_le_sub_one_of_pos
    (div_pos (Real.sqrt_pos.2 hp') (Real.sqrt_pos.2 hx'))
  rw [Real.log_div (Real.sqrt_pos.2 hp').ne' (Real.sqrt_pos.2 hx').ne',
    Real.log_sqrt hp, Real.log_sqrt hx] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*x by positivity)
  have hsx := Real.sq_sqrt hx
  have hsp := Real.sq_sqrt hp
  have he : x*(Real.sqrt p/Real.sqrt x) = Real.sqrt x * Real.sqrt p := by
    field_simp [(Real.sqrt_pos.2 hx').ne']
    nlinarith [hsx]
  unfold scalarKL
  nlinarith

noncomputable def divergence (p q : W → ℝ) : ℝ :=
  ∑ w, scalarKL (p w) (q w)

theorem divergence_eq_log (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q) :
    divergence p q = ∑ w, p w * (Real.log (p w)-Real.log (q w)) := by
  unfold divergence scalarKL
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2]
  ring

/-- KL >= 2 H², with H² = 1 - affinity. -/
theorem divergence_ge_hellinger (p q : W → ℝ) (hp : IsPmf p)
    (hq : IsPmf q) (hs : ∀ w, 0 < p w → 0 < q w) :
    2*(1-hellinger p q) ≤ divergence p q := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun w _ => scalarKL_ge_sqrt_gap (p w) (q w) (hp.1 w) (hq.1 w) (hs w))
  rw [hellinger_sq_identity p q hp.1 hq.1 hp.2 hq.2] at h
  unfold divergence
  linarith

/-- An approximate empirical likelihood maximizer with log-score regret
eta must be close in Hellinger distance whenever the truth has small
empirical KL. This is deterministic, so sample reuse is permitted. -/
theorem approximate_score_gap (e p q : W → ℝ)
    (he : IsPmf e) (hp : IsPmf p) (hq : IsPmf q)
    (hsp : ∀ w, 0 < e w → 0 < p w)
    (hsq : ∀ w, 0 < e w → 0 < q w)
    (η : ℝ) (hscore : divergence e q ≤ divergence e p + η) :
    1-hellinger p q ≤ 2*divergence e p + η := by
  have hcoord (w : W) :
      (Real.sqrt (p w)-Real.sqrt (q w))^2 ≤
        2*(Real.sqrt (e w)-Real.sqrt (p w))^2 +
        2*(Real.sqrt (e w)-Real.sqrt (q w))^2 := by
    nlinarith [sq_nonneg (2*Real.sqrt (e w)-Real.sqrt (p w)-Real.sqrt (q w))]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => hcoord w)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hellinger_sq_identity p q hp.1 hq.1 hp.2 hq.2,
    hellinger_sq_identity e p he.1 hp.1 he.2 hp.2,
    hellinger_sq_identity e q he.1 hq.1 he.2 hq.2] at h
  linarith [divergence_ge_hellinger e p he hp hsp,
    divergence_ge_hellinger e q he hq hsq]

/-- The indicator sum of a particular read type. -/
noncomputable def hits (w : W) (n : ℕ) (r : Fin n → W) : ℕ :=
  (Finset.univ.filter (fun i => r i = w)).card

noncomputable def freq (w : W) (n : ℕ) (r : Fin n → W) : ℝ :=
  (hits w n r : ℝ) / n

omit [Fintype W] in theorem hits_le (w : W) (n : ℕ) (r : Fin n → W) : hits w n r ≤ n := by
  unfold hits
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)

omit [Fintype W] in theorem hits_eq_sum (w : W) (n : ℕ) (r : Fin n → W) :
    (hits w n r : ℝ) = ∑ i, if r i = w then (1:ℝ) else 0 := by
  simp [hits]

theorem indicator_mgf (p : W → ℝ) (hp : IsPmf p) (w : W) (t : ℝ) :
    ∑ y, p y * Real.exp (t*(if y=w then 1 else 0)) =
      1 + p w*(Real.exp t-1) := by
  classical
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ w)]
  have h : (∑ y ∈ Finset.univ.erase w, p y * Real.exp (t*(if y=w then 1 else 0))) =
      ∑ y ∈ Finset.univ.erase w, p y := by
    apply Finset.sum_congr rfl
    intro y hy
    simp [(Finset.mem_erase.mp hy).1]
  rw [h]
  simp only [ite_true, mul_one]
  have hs := Finset.sum_erase_add Finset.univ p (Finset.mem_univ w)
  rw [hp.2] at hs
  linarith

/-- A binomial indicator count is dominated in exponential moments by
Poisson(n p), for either sign of t. -/
theorem hits_mgf_le (p : W → ℝ) (hp : IsPmf p) (w : W) (n : ℕ) (t : ℝ) :
    ∑ r : Fin n → W, tupleLikelihood p n r * Real.exp (t*(hits w n r:ℝ))
      ≤ Real.exp ((n:ℝ)*p w*(Real.exp t-1)) := by
  simp_rw [hits_eq_sum]
  change (∑ r : Fin n → W, tupleLikelihood p n r * Real.exp (t * ∑ i, (fun y => if y=w then (1:ℝ) else 0) (r i))) ≤ _
  rw [FiniteCategoricalHoeffding.tuple_mgf p (fun y => if y=w then (1:ℝ) else 0) n t, indicator_mgf p hp w t]
  have hbase : 0 ≤ 1+p w*(Real.exp t-1) := by
    rw [← indicator_mgf p hp w t]
    exact Finset.sum_nonneg (fun y _ => mul_nonneg (hp.1 y) (Real.exp_pos _).le)
  have h := pow_le_pow_left₀ hbase (by simpa [add_comm] using Real.add_one_le_exp (p w*(Real.exp t-1))) n
  rw [← Real.exp_nat_mul] at h
  have harg : (n:ℝ)*(p w*(Real.exp t-1)) = (n:ℝ)*p w*(Real.exp t-1) := by ring
  rw [harg] at h
  exact h

#print axioms scalarKL_ge_sqrt_gap
#print axioms approximate_score_gap
#print axioms hits_mgf_le


/-- Markov bound for any signed exponential moment threshold. -/
theorem hits_exp_tail (p : W → ℝ) (hp : IsPmf p) (w : W) (n : ℕ)
    (t a : ℝ) :
    eventProb p n (fun r => a ≤ t*(hits w n r:ℝ)) ≤
      Real.exp ((n:ℝ)*p w*(Real.exp t-1)-a) := by
  have h (r : Fin n → W) :
      (if a ≤ t*(hits w n r:ℝ) then tupleLikelihood p n r else 0) ≤
      tupleLikelihood p n r*Real.exp (t*(hits w n r:ℝ))/Real.exp a := by
    have hnn := tupleLikelihood_nonneg p n r hp.1
    split_ifs with hh
    · apply (le_div_iff₀ (Real.exp_pos a)).mpr
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) hnn
    · positivity
  unfold eventProb
  calc
    _ ≤ ∑ r : Fin n → W, tupleLikelihood p n r*Real.exp (t*(hits w n r:ℝ))/Real.exp a :=
      Finset.sum_le_sum (fun r _ => h r)
    _ ≤ Real.exp ((n:ℝ)*p w*(Real.exp t-1))/Real.exp a := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (hits_mgf_le p hp w n t) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_sub]

/-- Positive frequency threshold. This works at p=1 too, and for
both sides of the mean, without asymptotic approximations. -/
theorem hits_kl_upper (p : W → ℝ) (hp : IsPmf p) (w : W)
    (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x)
    (hpw : 0 < p w) (hpx : p w ≤ x) :
    eventProb p n (fun r => x ≤ freq w n r) ≤
      Real.exp (-(n:ℝ)*scalarKL x (p w)) := by
  let t := Real.log (x/p w)
  have ht : 0 ≤ t := Real.log_nonneg ((le_div_iff₀ hpw).mpr (by simpa using hpx))
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := hits_exp_tail p hp w n t ((n:ℝ)*x*t)
  have hm := eventProb_mono p hp n (fun r => x ≤ freq w n r) (fun r => (n:ℝ)*x*t ≤ t*(hits w n r:ℝ)) (fun r (hr : x ≤ freq w n r) => by
    have hh := (le_div_iff₀ hnR).mp hr
    have hmul := mul_le_mul_of_nonneg_right hh ht
    dsimp [freq] at *
    nlinarith)
  refine hm.trans (h.trans_eq ?_)
  congr 1
  dsimp [t,scalarKL]
  rw [Real.exp_log (div_pos hx hpw), Real.log_div hx.ne' hpw.ne']
  field_simp
  ring

theorem hits_kl_lower_pos (p : W → ℝ) (hp : IsPmf p) (w : W)
    (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x)
    (hpw : 0 < p w) (hxp : x ≤ p w) :
    eventProb p n (fun r => freq w n r ≤ x) ≤
      Real.exp (-(n:ℝ)*scalarKL x (p w)) := by
  let t := Real.log (x/p w)
  have ht : t ≤ 0 := Real.log_nonpos (div_pos hx hpw).le ((div_le_iff₀ hpw).mpr (by simpa using hxp))
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := hits_exp_tail p hp w n t ((n:ℝ)*x*t)
  have hm := eventProb_mono p hp n (fun r => freq w n r ≤ x) (fun r => (n:ℝ)*x*t ≤ t*(hits w n r:ℝ)) (fun r (hr : freq w n r ≤ x) => by
    have hh := (div_le_iff₀ hnR).mp hr
    have hmul := mul_le_mul_of_nonpos_right hh ht
    dsimp [freq] at *
    nlinarith)
  refine hm.trans (h.trans_eq ?_)
  congr 1
  dsimp [t,scalarKL]
  rw [Real.exp_log (div_pos hx hpw), Real.log_div hx.ne' hpw.ne']
  field_simp
  ring

/-- Zero hits, including at degenerate read laws. -/
theorem zero_hits_exact (p : W → ℝ) (hp : IsPmf p) (w : W) (n : ℕ) :
    eventProb p n (fun r => hits w n r = 0) = (1-p w)^n := by
  let q : W → ℝ := fun y => if y=w then 0 else p y
  have hsum : ∑ y, q y = 1-p w := by
    rw [← Finset.sum_erase_add Finset.univ q (Finset.mem_univ w)]
    have h : (∑ y ∈ Finset.univ.erase w, q y) = ∑ y ∈ Finset.univ.erase w, p y := by
      apply Finset.sum_congr rfl
      intro y hy
      simp [q, (Finset.mem_erase.mp hy).1]
    rw [h]
    simp only [q,ite_true,add_zero]
    have hs := Finset.sum_erase_add Finset.univ p (Finset.mem_univ w)
    rw [hp.2] at hs
    linarith
  rw [← hsum, ← sum_tupleLikelihood q n]
  unfold eventProb
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : ∃ i, r i = w
  · obtain ⟨i,hi⟩ := h
    have hnz : hits w n r ≠ 0 := by
      unfold hits
      exact Finset.card_ne_zero.mpr ⟨i, by simp [hi]⟩
    simp only [ite_eq_right hnz]
    unfold tupleLikelihood
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [q,hi])
  · push Not at h
    have hz : hits w n r = 0 := by
      unfold hits
      apply Finset.card_eq_zero.mpr
      ext i
      simp [h i]
    simp only [ite_eq_left hz]
    unfold tupleLikelihood
    apply Finset.prod_congr rfl
    intro i _
    simp [q,h i]

theorem zero_hits_kl (p : W → ℝ) (hp : IsPmf p) (w : W) (n : ℕ) :
    eventProb p n (fun r => hits w n r=0) ≤ Real.exp (-(n:ℝ)*scalarKL 0 (p w)) := by
  rw [zero_hits_exact p hp]
  have hp1 : p w ≤ 1 := by
    rw [← hp.2]
    exact Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ w)
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr hp1) (Real.one_sub_le_exp_neg (p w)) n
  rw [← Real.exp_nat_mul] at hh
  simpa [scalarKL,neg_mul, mul_neg] using hh

#print axioms hits_kl_upper
#print axioms hits_kl_lower_pos
#print axioms zero_hits_kl


omit [Fintype W] in
/-- A tuple that contains a read of zero true mass itself has zero mass. -/
theorem zero_mass_of_positive_hits (p : W → ℝ) (w : W) (n : ℕ)
    (r : Fin n → W) (hpw : p w=0) (hh : 0 < hits w n r) :
    tupleLikelihood p n r=0 := by
  have he : (Finset.univ.filter (fun i : Fin n => r i=w)).Nonempty :=
    Finset.card_pos.mp hh
  obtain ⟨i,hi⟩ := he
  have hr := (Finset.mem_filter.mp hi).2
  unfold tupleLikelihood
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hr,hpw])

theorem zero_mass_event (p : W → ℝ) (n : ℕ) (E : (Fin n → W) → Prop)
    (h : ∀ r, E r → tupleLikelihood p n r=0) : eventProb p n E=0 := by
  unfold eventProb
  apply Finset.sum_eq_zero
  intro r _
  by_cases hr : E r
  · simp [hr,h r hr]
  · simp [hr]

theorem event_dec_eq (p : W → ℝ) (n : ℕ) (E : (Fin n → W) → Prop)
    (d d' : DecidablePred E) :
    @eventProb W _ p n E d = @eventProb W _ p n E d' := by
  rw [Subsingleton.elim d d']

/-- The scalar empirical divergence has a two-sided tail with no
factor depending on sample size. Choose the least feasible count on
the upper side and the greatest on the lower side. Monotonicity of
the divergence is not needed. -/
theorem scalar_empirical_tail (p : W → ℝ) (hp : IsPmf p) (w : W)
    (n : ℕ) (hn : 0<n) (a : ℝ) (ha : 0<a) :
    eventProb p n (fun r => a ≤ scalarKL (freq w n r) (p w)) ≤
      2*Real.exp (-(n:ℝ)*a) := by
  classical
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  by_cases hz : p w=0
  · have h0 : eventProb p n (fun r => a ≤ scalarKL (freq w n r) (p w))=0 := by
      apply zero_mass_event
      intro r hr
      apply zero_mass_of_positive_hits p w n r hz
      by_contra! h
      have hh : hits w n r=0 := by omega
      simp [freq,hh,hz,scalarKL] at hr
      linarith
    rw [h0]
    positivity
  have hpw : 0<p w := lt_of_le_of_ne (hp.1 w) (Ne.symm hz)
  let U : Finset ℕ := (Finset.range (n+1)).filter
    (fun k => p w≤(k:ℝ)/n ∧ a≤ scalarKL ((k:ℝ)/n) (p w))
  let D : Finset ℕ := (Finset.range (n+1)).filter
    (fun k => (k:ℝ)/n≤p w ∧ a≤ scalarKL ((k:ℝ)/n) (p w))
  have hu : eventProb p n (fun r => hits w n r ∈ U) ≤ Real.exp (-(n:ℝ)*a) := by
    by_cases hU : U.Nonempty
    · let k := U.min' hU
      have hk : k∈U := Finset.min'_mem U hU
      have hku := (Finset.mem_filter.mp hk).2
      have hx : 0<(k:ℝ)/n := hpw.trans_le hku.1
      have ht := hits_kl_upper p hp w n hn ((k:ℝ)/n) hx hpw hku.1
      have hm := eventProb_mono p hp n (fun r => hits w n r ∈ U)
        (fun r => (k:ℝ)/n≤freq w n r) (fun r hr => by
          have hh : k≤hits w n r := Finset.min'_le U _ hr
          exact div_le_div_of_nonneg_right (by exact_mod_cast hh) hnR.le)
      have hb : Real.exp (-(n:ℝ)*scalarKL ((k:ℝ)/n) (p w)) ≤ Real.exp (-(n:ℝ)*a) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hku.2 (by linarith))
      convert hm.trans (ht.trans hb) using 1 <;> apply event_dec_eq
    · have h0 : eventProb p n (fun r => hits w n r ∈ U)=0 :=
        by
          convert zero_mass_event p n (fun r => hits w n r ∈ U) (fun r hr => False.elim (hU ⟨_,hr⟩)) using 1 <;> apply event_dec_eq
      rw [h0]
      positivity
  have hd : eventProb p n (fun r => hits w n r ∈ D) ≤ Real.exp (-(n:ℝ)*a) := by
    by_cases hD : D.Nonempty
    · let k := D.max' hD
      have hk : k∈D := Finset.max'_mem D hD
      have hkd := (Finset.mem_filter.mp hk).2
      by_cases hk0 : k=0
      · have hm := eventProb_mono p hp n (fun r => hits w n r ∈ D)
          (fun r => hits w n r=0) (fun r hr => by
            have hh : hits w n r≤k := Finset.le_max' D _ hr
            omega)
        have hh : a≤ scalarKL 0 (p w) := by simpa [hk0] using hkd.2
        have hb : Real.exp (-(n:ℝ)*scalarKL 0 (p w)) ≤ Real.exp (-(n:ℝ)*a) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (by linarith))
        have ht : @eventProb W _ p n (fun r => hits w n r=0)
            (fun _ => Classical.propDecidable _) ≤ Real.exp (-(n:ℝ)*scalarKL 0 (p w)) := by
          convert zero_hits_kl p hp w n using 1 <;> apply event_dec_eq
        convert hm.trans (ht.trans hb) using 1 <;> apply event_dec_eq
      · have hx : 0<(k:ℝ)/n := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) hnR
        have ht := hits_kl_lower_pos p hp w n hn ((k:ℝ)/n) hx hpw hkd.1
        have hm := eventProb_mono p hp n (fun r => hits w n r ∈ D)
          (fun r => freq w n r≤(k:ℝ)/n) (fun r hr => by
            have hh : hits w n r≤k := Finset.le_max' D _ hr
            exact div_le_div_of_nonneg_right (by exact_mod_cast hh) hnR.le)
        have hb : Real.exp (-(n:ℝ)*scalarKL ((k:ℝ)/n) (p w)) ≤ Real.exp (-(n:ℝ)*a) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hkd.2 (by linarith))
        convert hm.trans (ht.trans hb) using 1 <;> apply event_dec_eq
    · have h0 : eventProb p n (fun r => hits w n r ∈ D)=0 :=
        by
          convert zero_mass_event p n (fun r => hits w n r ∈ D) (fun r hr => False.elim (hD ⟨_,hr⟩)) using 1 <;> apply event_dec_eq
      rw [h0]
      positivity
  have hm := eventProb_mono p hp n (fun r => a≤ scalarKL (freq w n r) (p w))
    (fun r => hits w n r∈U ∨ hits w n r∈D) (fun r hr => by
      have hh : hits w n r∈Finset.range (n+1) := Finset.mem_range.mpr (by
        have := hits_le w n r
        omega)
      rcases le_total (p w) (freq w n r) with h|h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hh,h,hr⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hh,h,hr⟩))
  have hsum := eventProb_or_le p hp n (fun r => hits w n r∈U) (fun r => hits w n r∈D)
  refine hm.trans ?_
  calc
    _ ≤ eventProb p n (fun r => hits w n r∈U) + eventProb p n (fun r => hits w n r∈D) := by
      convert hsum using 1 <;> first | apply event_dec_eq | (congr 1 <;> apply event_dec_eq)
    _ ≤ _ := by linarith

/-- Empirical categorical KL has an exponential tail with fixed
alphabet factor, not a polynomial in n. -/
theorem empirical_divergence_tail (p : W → ℝ) (hp : IsPmf p)
    (n : ℕ) (hn : 0<n) (a : ℝ) (ha : 0<a) :
    eventProb p n (fun r => a≤divergence (fun w => freq w n r) p) ≤
      2*(Fintype.card W:ℝ)*Real.exp (-(n:ℝ)*a/(Fintype.card W:ℝ)) := by
  classical
  have hcard : 0<Fintype.card W := by
    by_contra! h
    have hz : Fintype.card W=0 := by omega
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hz
    have hs : (∑ w, p w)=0 := Finset.sum_eq_zero (fun w _ => isEmptyElim w)
    linarith [hp.2,hs]
  have hc : 0<(Fintype.card W:ℝ) := by exact_mod_cast hcard
  let b := a/(Fintype.card W:ℝ)
  have hb : 0<b := div_pos ha hc
  have hm := eventProb_mono p hp n
    (fun r => a≤divergence (fun w => freq w n r) p)
    (fun r => ∃ w, b≤ scalarKL (freq w n r) (p w)) (fun r hr => by
      by_contra! h
      have hh : (∑ w, scalarKL (freq w n r) (p w)) < ∑ _ : W, b := by
        apply Finset.sum_lt_sum
        · intro w _
          exact (h w).le
        · obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<(Finset.univ : Finset W).card by simpa using hcard)
          exact ⟨w,hw,h w⟩
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
      have he : (Fintype.card W:ℝ)*b=a := by dsimp [b]; field_simp
      change a≤∑ w, scalarKL (freq w n r) (p w) at hr
      linarith)
  refine hm.trans ?_
  calc
    _ ≤ ∑ w : W, eventProb p n (fun r => b ≤ scalarKL (freq w n r) (p w)) := by
      convert eventProb_exists_le p hp n (fun w r => b ≤ scalarKL (freq w n r) (p w)) using 1 <;> apply event_dec_eq
    _ ≤ ∑ _ : W, 2*Real.exp (-(n:ℝ)*b) :=
      Finset.sum_le_sum (fun w _ => scalar_empirical_tail p hp w n hn b hb)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      dsimp [b]
      rw [show -(n:ℝ)*(a/(Fintype.card W:ℝ)) =
        -(n:ℝ)*a/(Fintype.card W:ℝ) by ring]
      ring

#print axioms scalar_empirical_tail
#print axioms empirical_divergence_tail


theorem freq_pmf (n : ℕ) (hn : 0<n) (r : Fin n → W) :
    IsPmf (fun w => freq w n r) := by
  constructor
  · intro w
    unfold freq
    positivity
  · have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [freq, ← Finset.sum_div, hits_eq_sum]
    rw [Finset.sum_comm]
    simp [h]

/-- The empirical law's support is contained in the true support
on every tuple with positive probability. -/
theorem freq_support (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (r : Fin n → W) (hr : tupleLikelihood p n r ≠ 0) :
    ∀ w, 0 < freq w n r → 0 < p w := by
  intro w hw
  by_contra! h
  have hz : p w=0 := le_antisymm h (hp.1 w)
  have hh : 0<hits w n r := by
    by_contra! h'
    have he : hits w n r=0 := by omega
    simp [freq,he] at hw
  exact hr (zero_mass_of_positive_hits p w n r hz hh)

/-- Log-likelihood score on the full tuple is n times its empirical score.
No positivity is required for the identity with Lean's total log;
the selection theorem separately enforces the observed support condition. -/
theorem empirical_log_score (q : W → ℝ) (n : ℕ) (hn : 0<n)
    (r : Fin n → W) :
    (n:ℝ)*(∑ w, freq w n r*Real.log (q w)) =
      ∑ i, Real.log (q (r i)) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.mul_sum]
  simp only [freq, hits_eq_sum]
  calc
    _ = ∑ w : W, (∑ i, if r i=w then (1:ℝ) else 0)*Real.log (q w) := by
      apply Finset.sum_congr rfl
      intro w _
      field_simp
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp

theorem divergence_score_regret (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (n : ℕ) (hn : 0<n) (r : Fin n → W) (s : ℝ)
    (hscore : (∑ i, Real.log (p (r i))) ≤ (∑ i, Real.log (q (r i))) + s) :
    divergence (fun w => freq w n r) q ≤
      divergence (fun w => freq w n r) p + s/(n:ℝ) := by
  have he := freq_pmf n hn r
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  rw [divergence_eq_log _ q he hq, divergence_eq_log _ p he hp]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [← empirical_log_score p n hn r, ← empirical_log_score q n hn r] at hscore
  have h := (le_div_iff₀ hnR).mpr (show
    ((∑ w, freq w n r*Real.log (p w)) -
      (∑ w, freq w n r*Real.log (q w)))*(n:ℝ) ≤ s by nlinarith)
  linarith

/-- Any data-dependent approximate likelihood selector, evaluated on the
same observations used to generate its candidates, satisfies a finite-sample
error bound without any candidate-list cardinality factor. The good event
certifies that a wrong candidate is valid and separated, and that the
truth's score is beaten to within the allowed slack. -/
theorem selection_error_bound (p : W → ℝ) (hp : IsPmf p) (n : ℕ) (hn : 0<n)
    (q : (Fin n → W) → W → ℝ)
    (bad good : (Fin n → W) → Prop) (gap s : ℝ)
    (hgap : s/(n:ℝ) < gap)
    (hgood : ∀ r, good r → bad r → tupleLikelihood p n r ≠ 0 →
      IsPmf (q r) ∧
      (∀ w, 0 < freq w n r → 0 < q r w) ∧
      gap ≤ 1-hellinger p (q r) ∧
      (∑ i, Real.log (p (r i))) ≤ (∑ i, Real.log (q r (r i))) + s) :
    eventProb p n bad ≤ eventProb p n (fun r => ¬good r) +
      2*(Fintype.card W:ℝ)*Real.exp
        (-(n:ℝ)*(gap-s/(n:ℝ))/(2*(Fintype.card W:ℝ))) := by
  let a := (gap-s/(n:ℝ))/2
  have ha : 0<a := by dsimp [a]; linarith
  let impossible : (Fin n → W) → Prop := fun r => tupleLikelihood p n r=0
  let tail : (Fin n → W) → Prop := fun r => a≤divergence (fun w => freq w n r) p
  have hm := eventProb_mono p hp n bad
    (fun r => ¬good r ∨ impossible r ∨ tail r) (fun r hr => by
      by_cases hg : good r
      · by_cases hz : tupleLikelihood p n r=0
        · exact Or.inr (Or.inl hz)
        · obtain ⟨hq,hs,hd,hsc⟩ := hgood r hg hr hz
          have hreg := divergence_score_regret p (q r) hp hq n hn r s hsc
          have hbound := approximate_score_gap (fun w => freq w n r) p (q r)
            (freq_pmf n hn r) hp hq (freq_support p hp n r hz) hs _ hreg
          exact Or.inr (Or.inr (by dsimp [tail,a]; linarith))
      · exact Or.inl hg)
  have hzero : eventProb p n impossible=0 :=
    zero_mass_event p n impossible (fun _ hr => hr)
  have ht : eventProb p n tail ≤ 2*(Fintype.card W:ℝ)*
      Real.exp (-(n:ℝ)*a/(Fintype.card W:ℝ)) :=
    empirical_divergence_tail p hp n hn a ha
  have hu := eventProb_or_le p hp n (fun r => ¬good r)
    (fun r => impossible r ∨ tail r)
  have hv := eventProb_or_le p hp n impossible tail
  have hh : (eventProb p n fun r => impossible r ∨ tail r) ≤
      2*(Fintype.card W:ℝ)*Real.exp (-(n:ℝ)*a/(Fintype.card W:ℝ)) := by
    rw [hzero,zero_add] at hv
    exact hv.trans ht
  refine hm.trans ?_
  have hu' : @eventProb W _ p n (fun r => ¬good r ∨ impossible r ∨ tail r)
      (fun _ => Classical.propDecidable _) ≤
      eventProb p n (fun r => ¬good r) + eventProb p n (fun r => impossible r ∨ tail r) := by
    convert hu using 1 <;> first | apply event_dec_eq | (congr 1 <;> apply event_dec_eq)
  refine hu'.trans ?_
  dsimp [a] at hh
  rw [show -(n:ℝ)*((gap-s/(n:ℝ))/2)/(Fintype.card W:ℝ) =
      -(n:ℝ)*(gap-s/(n:ℝ))/(2*(Fintype.card W:ℝ)) by ring] at hh
  exact add_le_add_right hh _

#print axioms selection_error_bound

end AssemblyP1.EmpiricalDivergence
