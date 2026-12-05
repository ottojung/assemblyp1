import AssemblyP1.OneSidedMomentBound
import AssemblyP1.FiniteCategoricalHoeffding

/-! The continuous positive-common-support moment and its tilted law.
These handle zero probabilities without assigning a finite log ratio to
impossible draws. -/
namespace AssemblyP1.OneSidedTilt
open FiniteReadRecovery OneSidedMomentBound Filter Finset
open scoped Classical BigOperators Topology

variable {W : Type*} [Fintype W]

noncomputable def logRatio (p q : W → ℝ) (w : W) : ℝ := Real.log (q w/p w)

noncomputable def term (p q : W → ℝ) (w : W) (t : ℝ) : ℝ :=
  if 0 < p w ∧ 0 < q w then p w * Real.exp (t*logRatio p q w) else 0

noncomputable def M (p q : W → ℝ) (t : ℝ) : ℝ :=
  ∑ w, term p q w t

noncomputable def M' (p q : W → ℝ) (t : ℝ) : ℝ :=
  ∑ w, term p q w t * logRatio p q w

omit [Fintype W] in
theorem term_nonneg (p q : W → ℝ) (w : W) (t : ℝ) : 0 ≤ term p q w t := by
  unfold term
  split_ifs with h
  · exact mul_nonneg h.1.le (Real.exp_pos _).le
  · rfl

theorem M_pos (p q : W → ℝ) (h : ∃ w, 0 < p w ∧ 0 < q w) (t : ℝ) :
    0 < M p q t := by
  obtain ⟨w,hw⟩ := h
  have he : 0 < term p q w t := by
    simp only [term,ite_eq_left hw]
    exact mul_pos hw.1 (Real.exp_pos _)
  exact he.trans_le (single_le_sum (fun v _ => term_nonneg p q v t) (mem_univ w))

theorem moment_eq_M (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q) (t : ℝ) (ht : 0 < t) :
    moment p q t = M p q t := by
  unfold moment M
  apply sum_congr rfl
  intro w _
  by_cases h : 0 < p w ∧ 0 < q w
  · rw [term,ite_eq_left h,Real.rpow_def_of_pos (div_pos h.2 h.1)]
    unfold logRatio
    rw [mul_comm (Real.log _)]
  · rw [term,ite_eq_right h]
    by_cases hz : p w=0
    · simp [hz]
    · have hp' : 0 < p w := lt_of_le_of_ne (hp.1 _) (Ne.symm hz)
      have hq' : q w=0 := le_antisymm (not_lt.mp (fun hq' => h ⟨hp',hq'⟩)) (hq.1 w)
      rw [hq',zero_div,Real.zero_rpow ht.ne',mul_zero]

theorem M_hasDerivAt (p q : W → ℝ) (t : ℝ) :
    HasDerivAt (M p q) (M' p q t) t := by
  unfold M M'
  have hd : ∀ w ∈ (univ : Finset W), HasDerivAt (term p q w) (term p q w t * logRatio p q w) t := by
    intro w _
    by_cases h : 0 < p w ∧ 0 < q w
    · simp only [term,ite_eq_left h]
      have hd := (((hasDerivAt_id t).mul_const (logRatio p q w)).exp).const_mul (p w)
      convert hd using 1
      · funext y
        simp [term,h]
      · simp only [id_eq,one_mul]
        ring
    · simp only [term,ite_eq_right h,zero_mul]
      have he : term p q w = fun _ => (0:ℝ) := by funext y; simp [term,h]
      rw [he]
      exact hasDerivAt_const _ _
  convert HasDerivAt.sum hd using 1
  ext u
  simp [Finset.sum_apply]

theorem M_continuous (p q : W → ℝ) : Continuous (M p q) :=
  continuous_iff_continuousAt.mpr (fun t => (M_hasDerivAt p q t).continuousAt)

theorem M'_continuous (p q : W → ℝ) : Continuous (M' p q) := by
  unfold M'
  apply continuous_finsetSum
  intro w _
  unfold term
  split_ifs
  · fun_prop
  · fun_prop

/-- A single read favoring the alternative makes the derivative of the
common-support moment strictly increasing. -/
theorem M'_strictMono (p q : W → ℝ) (h : ∃ w, 0 < p w ∧ p w < q w) :
    StrictMono (M' p q) := by
  intro a b hab
  unfold M'
  apply sum_lt_sum
  · intro w _
    by_cases hc : 0 < p w ∧ 0 < q w
    · simp only [term,ite_eq_left hc]
      let x := logRatio p q w
      change p w*Real.exp (a*x)*x ≤ p w*Real.exp (b*x)*x
      by_cases hx : 0 ≤ x
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr)) hc.1.le) hx
      · have hxb : b*x≤a*x := by nlinarith
        have hE := Real.exp_le_exp.mpr hxb
        have hm := mul_le_mul_of_nonneg_left hE hc.1.le
        exact mul_le_mul_of_nonpos_right hm (le_of_not_ge hx)
    · simp [term,hc]
  · obtain ⟨w,hp,hq⟩ := h
    refine ⟨w,mem_univ _,?_⟩
    have hc : 0 < p w ∧ 0 < q w := ⟨hp,hp.trans hq⟩
    have hx : 0 < logRatio p q w :=
      Real.log_pos ((one_lt_div hp).mpr hq)
    simp only [term,ite_eq_left hc]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab hx)) hp) hx

theorem M_tendsto_atTop (p q : W → ℝ) (h : ∃ w, 0 < p w ∧ p w < q w) :
    Tendsto (M p q) atTop atTop := by
  obtain ⟨w,hp,hq⟩ := h
  have hx : 0 < logRatio p q w := Real.log_pos ((one_lt_div hp).mpr hq)
  have ht : Tendsto (fun t : ℝ => t*logRatio p q w) atTop atTop := by
    simpa only [mul_comm,id_eq] using (tendsto_id.const_mul_atTop hx)
  have he := (Real.tendsto_exp_atTop.comp ht).const_mul_atTop hp
  apply tendsto_atTop_mono _ he
  intro t
  change p w*Real.exp (t*logRatio p q w) ≤ M p q t
  have hterm := single_le_sum (fun v _ => term_nonneg p q v t) (mem_univ w)
  simpa [M,term,show 0 < p w ∧ 0 < q w from ⟨hp,hp.trans hq⟩] using hterm

/-- A finite minimizer on [0,∞); if it is interior, its derivative is zero. -/
theorem exists_minimizer (p q : W → ℝ) (h : ∃ w, 0 < p w ∧ p w < q w) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ s : ℝ, 0 ≤ s → M p q t ≤ M p q s) ∧ t*M' p q t=0 := by
  have he := (M_tendsto_atTop p q h).eventually_gt_atTop (M p q 0)
  obtain ⟨B,hB⟩ := eventually_atTop.mp he
  let C := max B 1
  have hC : 0 ≤ C := (by norm_num : (0:ℝ)≤1).trans (le_max_right _ _)
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hC)
    (M_continuous p q).continuousOn
  have ht0 : 0 ≤ t := ht.1
  have hmin' (s : ℝ) (hs : 0 ≤ s) : M p q t ≤ M p q s := by
    by_cases hsc : s ≤ C
    · exact hmin ⟨hs,hsc⟩
    · have h0 := hmin (show (0:ℝ) ∈ Set.Icc 0 C from ⟨le_rfl,hC⟩)
      exact h0.trans (hB s ((le_max_left _ _).trans (le_of_not_ge hsc))).le
  refine ⟨t,ht0,hmin',?_⟩
  by_cases hz : t=0
  · simp [hz]
  · have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hz)
    have hminI : IsMinOn (M p q) (Set.Ici 0) t := fun s hs => hmin' s hs
    have hlocal : IsLocalMin (M p q) t :=
      hminI.isLocalMin (mem_of_superset (Ioi_mem_nhds hpos) (fun s hs => show 0 ≤ s from le_of_lt (show 0 < s from hs)))
    rw [hlocal.hasDerivAt_eq_zero (M_hasDerivAt p q t),mul_zero]

theorem optimal_eq_minimizer (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (t : ℝ) (ht : 0 ≤ t) (hm : ∀ s : ℝ, 0 ≤ s → M p q t ≤ M p q s) :
    optimalMoment p q = M p q t := by
  apply le_antisymm
  · by_cases ht' : 0 < t
    · rw [← moment_eq_M p q hp hq t ht']
      exact optimalMoment_le p q hp hq t ht'
    · have hz : t=0 := le_antisymm (not_lt.mp ht') ht
      subst t
      have htlim : Tendsto (M p q) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (M p q 0)) :=
        (M_continuous p q).continuousWithinAt
      apply le_of_tendsto_of_tendsto tendsto_const_nhds htlim
      filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with s hs
      have hs' : 0 < s := hs
      rw [← moment_eq_M p q hp hq s hs']
      exact optimalMoment_le p q hp hq s hs' 
  · unfold optimalMoment
    apply le_csInf
    · exact ⟨moment p q 1,⟨⟨1,by norm_num⟩,rfl⟩⟩
    · rintro _ ⟨s,rfl⟩
      change M p q t ≤ moment p q (s:ℝ)
      rw [moment_eq_M p q hp hq _ s.property]
      exact hm s s.property.le

noncomputable def tilted (p q : W → ℝ) (t : ℝ) (w : W) : ℝ :=
  term p q w t / M p q t

noncomputable def mean (p q : W → ℝ) (t : ℝ) : ℝ :=
  M' p q t / M p q t

theorem tilted_pmf (p q : W → ℝ) (t : ℝ) (hM : 0 < M p q t) :
    IsPmf (tilted p q t) := by
  refine ⟨fun w => div_nonneg (term_nonneg p q w t) hM.le,?_⟩
  unfold tilted
  rw [← sum_div,← M,div_self hM.ne']

theorem tilted_mean (p q : W → ℝ) (t : ℝ) :
    ∑ w, tilted p q t w * logRatio p q w = mean p q t := by
  unfold tilted mean M'
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro w _
  ring

theorem derivative_pos_after_min (p q : W → ℝ)
    (h : ∃ w, 0 < p w ∧ p w < q w)
    (a t : ℝ) (ha : 0 ≤ a) (ht : a < t)
    (hm : ∀ s : ℝ, 0 ≤ s → M p q a ≤ M p q s) :
    0 < M' p q t := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (M p q) (M' p q) ht
    (M_continuous p q).continuousOn (fun s _ => M_hasDerivAt p q s)
  have h0 : 0 ≤ M' p q u := by
    rw [he]
    exact div_nonneg (sub_nonneg.mpr (hm t (ha.trans ht.le))) (sub_nonneg.mpr ht.le)
  exact h0.trans_lt (M'_strictMono p q h hu.2)

/-- For any base below the optimal moment there is a positive tilt with
positive drift whose typical-set change-of-measure base exceeds it. -/
theorem exists_good_tilt (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (h : ∃ w, 0 < p w ∧ p w < q w)
    (b : ℝ) (hb : b < optimalMoment p q) :
    ∃ t ε : ℝ, 0 < t ∧ 0 < ε ∧ ε < mean p q t ∧ 0 < M p q t ∧
      b < M p q t * Real.exp (-t*(mean p q t+ε)) := by
  obtain ⟨a,ha,hmin,hzero⟩ := exists_minimizer p q h
  have hc : ∃ w, 0 < p w ∧ 0 < q w := by
    obtain ⟨w,hw,hq'⟩ := h
    exact ⟨w,hw,hw.trans hq'⟩
  have hM : ∀ t : ℝ, 0 < M p q t := M_pos p q hc
  have hopt := optimal_eq_minimizer p q hp hq a ha hmin
  let H : ℝ → ℝ := fun t => M p q t*Real.exp (-t*mean p q t)
  have hH : Continuous H := by
    unfold H mean
    apply (M_continuous p q).mul
    exact Real.continuous_exp.comp ((continuous_id.neg).mul ((M'_continuous p q).div (M_continuous p q) (fun t => (hM t).ne')))
  have hHa : H a = optimalMoment p q := by
    unfold H mean
    have he : -a*(M' p q a/M p q a) = 0 := by
      rw [show -a*(M' p q a/M p q a) = -(a*M' p q a)/M p q a by ring,hzero]
      simp
    rw [he,Real.exp_zero,mul_one,← hopt]
  have hgt : ∀ᶠ t : ℝ in nhdsWithin a (Set.Ioi a), b < H t := by
    apply (continuousAt_const.eventually_lt hH.continuousAt (by rwa [hHa])).filter_mono
    exact nhdsWithin_le_nhds
  have he : ∀ᶠ t : ℝ in nhdsWithin a (Set.Ioi a), a < t :=
    self_mem_nhdsWithin
  obtain ⟨t,ht,hHt⟩ := (he.and hgt).exists
  have htpos := ha.trans_lt ht
  have hmean : 0 < mean p q t := div_pos (derivative_pos_after_min p q h a t ha ht hmin) (hM t)
  let F : ℝ → ℝ := fun ε => M p q t*Real.exp (-t*(mean p q t+ε))
  have hF : Continuous F := by unfold F; fun_prop
  have hF0 : b < F 0 := by simpa [F,H] using hHt
  have hFgt : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), b < F ε :=
    (continuousAt_const.eventually_lt hF.continuousAt hF0).filter_mono nhdsWithin_le_nhds
  have hFlt : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < mean p q t :=
    (continuous_id.continuousAt.eventually_lt continuousAt_const hmean).filter_mono nhdsWithin_le_nhds
  have hεevent : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hbε,hlt⟩ := (hεevent.and (hFgt.and hFlt)).exists
  exact ⟨t,ε,htpos,hε,hlt,hM t,hbε⟩

#print axioms exists_good_tilt
#print axioms exists_minimizer
end AssemblyP1.OneSidedTilt
