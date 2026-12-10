import AssemblyP1.ExactMLSharpLower
import AssemblyP1.ExactMLBoundaryTilt

/-! Support-sensitive sharp error classification at finite interior tilts. -/
namespace AssemblyP1.ExactMLSharpSupport

open FiniteReadRecovery OneSidedMomentBound OneSidedTilt OneSidedExactRate
open ExactMLPrefactorTransfer ExactMLIntervalUpper ExactMLSharpLower PairMaskLaw
open Finset Filter
open scoped Classical BigOperators Topology

variable {W : Type*} [Fintype W]

def Favorable (p q : W → ℝ) : Prop := ∃ w, 0 < p w ∧ p w < q w

theorem tilt_pos_iff (p q : W → ℝ) (t : ℝ) (hM : 0 < M p q t) (w : W) :
    0 < tilted p q t w ↔ 0 < p w ∧ 0 < q w := by
  unfold tilted term
  by_cases h : 0 < p w ∧ 0 < q w
  · rw [ite_eq_left h]
    exact ⟨fun _ => h,fun _ => div_pos (mul_pos h.1 (Real.exp_pos _)) hM⟩
  · simp [h]

/-- In the negative-drift common-support case, the minimizing tilt is
strictly positive, centered, and has two distinct positive-mass scores. -/
theorem negative_drift_interior (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hf : Favorable p q) (hneg : mean p q 0 < 0) :
    ∃ t : ℝ, 0 < t ∧ 0 < M p q t ∧ M p q t = optimalMoment p q ∧
      mean p q t = 0 ∧ ∃ a b : W, 0 < tilted p q t a ∧ 0 < tilted p q t b ∧
        0 < logRatio p q a-logRatio p q b := by
  classical
  obtain ⟨a,ha,haq⟩ := hf
  have hf : Favorable p q := ⟨a,ha,haq⟩
  have hMpos (t : ℝ) := M_pos p q ⟨a,ha,ha.trans haq⟩ t
  obtain ⟨t,ht,hmin,hzero⟩ := exists_minimizer p q hf
  have hderneg : M' p q 0 < 0 := by
    unfold mean at hneg
    exact (div_neg_iff.mp hneg).resolve_left (fun h => not_lt_of_ge (hMpos 0).le h.2) |>.1
  have ht' : 0 < t := by
    by_contra! h
    have hz : t=0 := le_antisymm h ht
    have hev : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), M' p q s < 0 :=
      ((M'_continuous p q).continuousAt.eventually_lt continuousAt_const hderneg).filter_mono
        nhdsWithin_le_nhds
    have hpos : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < s := self_mem_nhdsWithin
    obtain ⟨s,hs,hsneg⟩ := (hpos.and hev).exists
    have hmin0 : ∀ s : ℝ, 0 ≤ s → M p q 0 ≤ M p q s := by simpa [hz] using hmin
    exact (not_lt_of_ge (derivative_pos_after_min p q hf 0 s le_rfl hs hmin0).le) hsneg
  have hopt := (optimal_eq_minimizer p q hp hq t ht hmin).symm
  have hmean : mean p q t = 0 := by
    unfold mean
    rw [(mul_eq_zero.mp hzero).resolve_left ht'.ne',zero_div]
  have hr := tilted_pmf p q t (hMpos t)
  have har : 0 < tilted p q t a := (tilt_pos_iff p q t (hMpos t) a).mpr ⟨ha,ha.trans haq⟩
  have hascore : 0 < logRatio p q a := Real.log_pos ((one_lt_div ha).mpr haq)
  have hb : ∃ b, 0 < tilted p q t b ∧ logRatio p q b < 0 := by
    by_contra! h
    have hnonneg (w : W) : 0 ≤ tilted p q t w * logRatio p q w := by
      by_cases hw : 0 < tilted p q t w
      · exact mul_nonneg hw.le (h w hw)
      · rw [le_antisymm (le_of_not_gt hw) (hr.1 w),zero_mul]
    have hsum : 0 < ∑ w, tilted p q t w * logRatio p q w :=
      (mul_pos har hascore).trans_le (single_le_sum (fun w _ => hnonneg w) (mem_univ a))
    rw [tilted_mean,hmean] at hsum
    exact lt_irrefl _ hsum
  obtain ⟨b,hbr,hbs⟩ := hb
  exact ⟨t,ht',hMpos t,hopt,hmean,a,b,har,hbr,by linarith⟩

/-- Nonnegative common-support drift places the minimum at zero. -/
theorem nonnegative_drift_base (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hf : Favorable p q) (hmean : 0 ≤ mean p q 0) :
    0 < M p q 0 ∧ optimalMoment p q = M p q 0 := by
  have hM : 0 < M p q 0 := by
    obtain ⟨a,ha,haq⟩ := hf
    exact M_pos p q ⟨a,ha,ha.trans haq⟩ 0
  have hder : 0 ≤ M' p q 0 := by
    unfold mean at hmean
    exact (div_nonneg_iff.mp hmean).resolve_right (fun h => not_le_of_gt hM h.2) |>.1
  obtain ⟨t,ht,hmin,hzero⟩ := exists_minimizer p q hf
  have hz : t=0 := by
    by_contra hn
    have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hn)
    have hlt := M'_strictMono p q hf ht'
    have hdt : M' p q t = 0 := (mul_eq_zero.mp hzero).resolve_left hn
    linarith
  exact ⟨hM,by simpa [hz] using optimal_eq_minimizer p q hp hq t ht hmin⟩

/-- The same sharp upper estimate applies on any positive common support,
not just the full alphabet. -/
theorem interior_pair_upper (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (t : ℝ) (ht : 0 < t) (hM : 0 < M p q t)
    (hopt : M p q t = optimalMoment p q)
    (a b : W) (ha : 0 < tilted p q t a) (hb : 0 < tilted p q t b)
    (hd : 0 < logRatio p q a-logRatio p q b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      pairError p q n ≤ C * (optimalMoment p q)^n / Real.sqrt ((n:ℝ)+1) := by
  classical
  let d := logRatio p q a-logRatio p q b
  let r := tilted p q t
  have hr := tilted_pmf p q t hM
  let θ := maskLaw r a b none
  have hθ : 0 < θ := mask_active_pos r a b ha hb
  have hden : 0 < 1-Real.exp (-t*d) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos ht hd]))
  let C := Real.sqrt (2/θ)/(1-Real.exp (-t*d))
  have hC : 0 < C := div_pos (Real.sqrt_pos.mpr (by positivity)) hden
  refine ⟨C,hC,fun n => ?_⟩
  have hlocal (k : ℕ) := finite_iid_interval_upper r (logRatio p q) hr a b ha hb hd n ((k:ℝ)*d)
  have hbound := upper_from_width_intervals p q hp hq t ht hM n
    (Real.sqrt (2 / (((n:ℝ)+1)*θ))) d hd (Real.sqrt_nonneg _) (by
      intro k
      convert hlocal k using 1
      · congr 1
        funext rr
        apply propext
        unfold score
        rw [add_mul,one_mul])
  rw [hopt] at hbound
  refine hbound.trans_eq ?_
  have hs : Real.sqrt (2/(((n:ℝ)+1)*θ)) =
      Real.sqrt (2/θ)/Real.sqrt ((n:ℝ)+1) := by
    rw [← Real.sqrt_div (by positivity : 0 ≤ 2/θ)]
    congr 1
    field_simp
  rw [hs]
  dsimp [C]
  ring

/-- Matching square-root prefactors in every negative-drift interior case,
even when some words have zero mass under either distribution. -/
theorem negative_drift_pair_order (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hf : Favorable p q) (hneg : mean p q 0 < 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c*(optimalMoment p q)^n/Real.sqrt ((n:ℝ)+1) ≤ pairError p q n ∧
      pairError p q n ≤ C*(optimalMoment p q)^n/Real.sqrt ((n:ℝ)+1) := by
  obtain ⟨t,ht,hM,hopt,hm,a,b,ha,hb,hd⟩ := negative_drift_interior p q hp hq hf hneg
  obtain ⟨c,hc,hlow⟩ := interior_pair_lower p q hp hq t ht hM hopt hm a b ha hb hd
  obtain ⟨C,hC,hupper⟩ := interior_pair_upper p q hp hq t ht hM hopt a b ha hb hd
  exact ⟨c,C,hc,hC,hlow.mono (fun n hn => ⟨hn,hupper n⟩)⟩

#print axioms negative_drift_interior
#print axioms nonnegative_drift_base
#print axioms negative_drift_pair_order
end AssemblyP1.ExactMLSharpSupport
