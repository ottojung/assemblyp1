import AssemblyP1.IidStreamMeasure
import AssemblyP1.ExactMLSharpSupport
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The ordinary CLT for a centered finite score, on the same iid
stream whose finite prefixes define the project's exact risk. -/
namespace AssemblyP1.ExactMLCenteredSign

open MeasureTheory ProbabilityTheory Filter Finset
open FiniteReadRecovery IidStreamMeasure
open scoped BigOperators Classical Topology ENNReal

theorem gaussian_half :
    (gaussianReal 0 1 (Set.Ici 0)).toReal = (1:ℝ)/2 := by
  let μ := gaussianReal 0 1
  let : NullSingletonClass μ := nullSingletonClass_gaussianReal (by norm_num)
  have hsym : μ (Set.Ici 0) = μ (Set.Iic 0) := by
    have he : μ.map (fun x : ℝ => -x) = μ := by simpa [μ] using
      (gaussianReal_map_neg (μ:=0) (v:=1))
    have hh := congrArg (fun m : Measure ℝ => m (Set.Ici 0)) he
    rw [Measure.map_apply (by fun_prop) measurableSet_Ici] at hh
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ici 0 = Set.Iic 0 := by ext x; simp
    rw [hpre] at hh
    exact hh.symm
  have hio : μ (Set.Iic 0) = μ (Set.Iio 0) := by
    have he : Set.Iic (0:ℝ) = Set.Iio 0 ∪ {0} := by
      ext x
      simp only [Set.mem_Iic,Set.mem_union,Set.mem_Iio,Set.mem_singleton_iff]
      exact le_iff_lt_or_eq
    rw [he,measure_union (by rw [Set.disjoint_singleton_right]; simp) (measurableSet_singleton _)]
    simp
  have hsum : μ (Set.Iio 0) + μ (Set.Ici 0) = 1 := by
    rw [← measure_union (by exact Set.disjoint_left.mpr (fun x hx hy => not_lt_of_ge (show 0 ≤ x from hy) (show x < 0 from hx)))
      measurableSet_Ici]
    have he : Set.Iio (0:ℝ) ∪ Set.Ici 0 = Set.univ := by ext x; simp
    rw [he,measure_univ]
  have h := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),ENNReal.toReal_one] at h
  rw [← hio,← hsym] at h
  change (μ (Set.Ici 0)).toReal = _
  linarith

/-- The exact finite sum probability of a nonnegative centered score
converges to one half whenever a nonzero score has positive mass. -/
theorem centered_sign_limit {W : Type} [Fintype W] (p X : W → ℝ) (hp : IsPmf p)
    (hm : ∑ w, p w*X w = 0)
    (hnonzero : ∃ w, 0 < p w ∧ X w ≠ 0) :
    Tendsto (fun n : ℕ => eventProb p n (fun r => 0 ≤ ∑ i, X (r i))) atTop (𝓝 (1/2:ℝ)) := by
  classical
  let : MeasurableSpace W := ⊤
  let : DiscreteMeasurableSpace W := ⟨fun _ => trivial⟩
  let Q := (pmf p hp).toMeasure
  let P := streamMeasure p hp
  let : IsProbabilityMeasure P := streamMeasure_prob p hp
  let : ∀ _ : ℕ, IsProbabilityMeasure Q := fun _ => PMF.toMeasure.isProbabilityMeasure _
  let v := ∑ w, p w*(X w)^2
  have hv : 0 < v := by
    obtain ⟨w,hw,hx⟩ := hnonzero
    exact (mul_pos hw (sq_pos_of_ne_zero hx)).trans_le
      (single_le_sum (fun w _ => mul_nonneg (hp.1 w) (sq_nonneg _)) (mem_univ w))
  let f : W → ℝ := fun w => X w/Real.sqrt v
  let U : ℕ → (ℕ → W) → ℝ := fun i x => f (x i)
  have hU (i : ℕ) : Measurable (U i) := (Measurable.of_discrete (f:=f)).comp (measurable_pi_apply i)
  have hmap (i : ℕ) : P.map (fun x => x i) = Q := by
    change (Measure.infinitePi (fun _ : ℕ => Q)).map (fun x => x i) = Q
    exact Measure.infinitePi_map_eval (fun _ : ℕ => Q) i
  have hI (i : ℕ) (g : W → ℝ) :
      ∫ x, g (x i) ∂P = ∑ w, p w*g w := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, hmap, PMF.integral_eq_sum]
    apply sum_congr rfl
    intro w _
    simp [pmf,ENNReal.toReal_ofReal (hp.1 w),smul_eq_mul]
  have h0 : ∫ x, U 0 x ∂P = 0 := by
    rw [hI 0 f]
    dsimp [f]
    simp_rw [← mul_div_assoc,← sum_div,hm,zero_div]
  have h1 : ∫ x, (U 0 x)^2 ∂P = 1 := by
    change (∫ x, (f (x 0))^2 ∂P) = 1
    rw [hI 0 (fun w => (f w)^2)]
    simp only [f,div_pow]
    simp_rw [← mul_div_assoc,← sum_div]
    change v/(Real.sqrt v)^2 = 1
    rw [Real.sq_sqrt hv.le,div_self hv.ne']
  have hindep : iIndepFun U P := by
    change iIndepFun (fun i x => f (x i)) (Measure.infinitePi (fun _ : ℕ => Q))
    exact iIndepFun_infinitePi (X:=fun _ : ℕ => f) (fun _ => Measurable.of_discrete)
  have hid (i : ℕ) : IdentDistrib (U i) (U 0) P P := by
    refine ⟨(hU i).aemeasurable,(hU 0).aemeasurable,?_⟩
    change P.map (f ∘ (fun x => x i)) = P.map (f ∘ (fun x => x 0))
    rw [← Measure.map_map (Measurable.of_discrete (f:=f)) (measurable_pi_apply i),
      ← Measure.map_map (Measurable.of_discrete (f:=f)) (measurable_pi_apply 0),hmap,hmap]
  have hY : HasLaw (fun x : ℝ => x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable,by simp⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum hY h0 h1 hindep hid
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hfront : Measure.map (fun x : ℝ => x) (gaussianReal 0 1) (frontier (Set.Ici 0)) = 0 := by
    simp
  have hweak := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hclt.tendsto hfront
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top
    (Measure.map (fun x : ℝ => x) (gaussianReal 0 1)) (Set.Ici 0))).comp hweak
  have hlim' : Tendsto (fun n : ℕ =>
      (P.map (fun x => (Real.sqrt n)⁻¹ * ∑ i ∈ range n,U i x) (Set.Ici 0)).toReal)
      atTop (𝓝 (1/2:ℝ)) := by
    simpa [Function.comp_def,gaussian_half] using hlim
  apply hlim'.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hmeas : Measurable (fun x => (Real.sqrt n)⁻¹ * ∑ i ∈ range n,U i x) := by
    exact Measurable.const_mul (Finset.measurable_fun_sum _ (fun i _ => hU i)) _
  rw [Measure.map_apply hmeas measurableSet_Ici]
  have he : (fun x : ℕ → W => (Real.sqrt n)⁻¹ * ∑ i ∈ range n,U i x) ⁻¹' Set.Ici 0 =
      prefixEvent n (fun r => 0 ≤ ∑ i, X (r i)) := by
    ext x
    change 0 ≤ (Real.sqrt n)⁻¹ * ∑ i ∈ range n,U i x ↔ 0 ≤ ∑ i : Fin n, X (x i.val)
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => X (x i))]
    simp only [U,f,← sum_div]
    rw [mul_nonneg_iff_of_pos_left (inv_pos.mpr (Real.sqrt_pos.mpr hnR))]
    constructor
    · intro h
      have hh := (le_div_iff₀ (Real.sqrt_pos.mpr hv)).mp h
      simpa using hh
    · intro h
      exact div_nonneg h (Real.sqrt_nonneg _)
  rw [he,measure_prefixEvent p hp]
  apply ENNReal.toReal_ofReal
  unfold eventProb
  exact sum_nonneg (fun r _ => by split_ifs; exact tupleLikelihood_nonneg p n r hp.1; exact le_rfl)

#print axioms gaussian_half
#print axioms centered_sign_limit
end AssemblyP1.ExactMLCenteredSign
