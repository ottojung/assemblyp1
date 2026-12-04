import AssemblyP1.ConceptualReadLaw
import AssemblyP1.IidStreamMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi

/-! Almost-sure empirical and approximate likelihood read-law convergence
on the actual infinite iid stream, using Mathlib’s strong law. -/
namespace AssemblyP1.ConceptualIidLaw
open MeasureTheory ProbabilityTheory Filter Finset
open FiniteReadRecovery IidStreamMeasure PopulationGibbs ConceptualReadLaw
open scoped BigOperators ENNReal Topology

variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

/-- Empirical frequencies after the first n draws of the iid stream. -/
noncomputable def freq (n : ℕ) (x : ℕ → W) (w : W) : ℝ := by
  classical
  exact (∑ i ∈ Finset.range n, if x i=w then (1:ℝ) else 0) / n

theorem ae_empirical_convergence (p : W → ℝ) (hp : IsPmf p) :
    ∀ᵐ x ∂streamMeasure p hp, ∀ w : W,
      Tendsto (fun n => freq n x w) atTop (𝓝 (p w)) := by
  classical
  apply ae_all_iff.mpr
  intro w
  let f : W → ℝ := fun u => if u=w then 1 else 0
  have hf : Measurable f := by
    apply Measurable.ite (measurableSet_singleton w) measurable_const measurable_const
  let X : ℕ → (ℕ → W) → ℝ := fun i x => f (x i)
  let : ∀ _ : ℕ, IsProbabilityMeasure (pmf p hp).toMeasure :=
    fun _ => PMF.toMeasure.isProbabilityMeasure _
  have hmap (i : ℕ) : (streamMeasure p hp).map (fun x => x i) = (pmf p hp).toMeasure := by
    unfold streamMeasure
    exact Measure.infinitePi_map_eval (fun _ : ℕ => (pmf p hp).toMeasure) i
  have hm (i : ℕ) : Measurable (X i) := hf.comp (measurable_pi_apply i)
  have hmapX (i : ℕ) : (streamMeasure p hp).map (X i) = ((pmf p hp).toMeasure).map f := by
    change (streamMeasure p hp).map (f ∘ fun x => x i) = _
    rw [← Measure.map_map hf (measurable_pi_apply i), hmap]
  have hi : iIndepFun X (streamMeasure p hp) := by
    unfold streamMeasure
    exact iIndepFun_infinitePi (X := fun _ : ℕ => f) (fun _ => hf)
  have hint : Integrable (X 0) (streamMeasure p hp) := by
    apply Integrable.of_bound (hm 0).aestronglyMeasurable 1
    filter_upwards with x
    change ‖f (x 0)‖ ≤ 1
    unfold f
    split_ifs <;> norm_num
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) (streamMeasure p hp) (streamMeasure p hp) :=
    ⟨(hm i).aemeasurable,(hm 0).aemeasurable,(hmapX i).trans (hmapX 0).symm⟩
  have hmean : (∫ x, X 0 x ∂streamMeasure p hp) = p w := by
    change (∫ x, f (x 0) ∂streamMeasure p hp) = p w
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable,hmap]
    rw [PMF.integral_eq_sum]
    simp [f,pmf, ENNReal.toReal_ofReal (hp.1 w), smul_eq_mul]
  have h := strong_law_ae_real X hint (fun i j hij => hi.indepFun hij) hid
  rw [hmean] at h
  filter_upwards [h] with x hx
  exact hx

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
/-- Positive sample sizes give normalized empirical laws. -/
theorem freq_isProb (n : ℕ) (hn : 0<n) (x : ℕ → W) :
    IsProb (freq n x) := by
  classical
  refine ⟨fun w => ?_,?_⟩
  · unfold freq
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> norm_num
  · unfold freq
    rw [← Finset.sum_div, Finset.sum_comm]
    have hs : (∑ i ∈ Finset.range n, ∑ w : W, if x i=w then (1:ℝ) else 0) = n := by
      simp
    rw [hs]
    exact div_self (by exact_mod_cast hn.ne')

/-- Almost-sure convergence of any sequence of probability laws with
vanishing per-read log likelihood regret relative to the true law.
Indexed by positive sample sizes n+1; all event hypotheses are explicit.
The law may be sample-dependent, with no finite candidate family. -/
theorem ae_approximate_law_consistency (p : W → ℝ) (hp : IsPmf p)
    (q : ℕ → (ℕ → W) → W → ℝ) (ε : ℕ → (ℕ → W) → ℝ)
    (h : ∀ᵐ x ∂streamMeasure p hp,
      (∀ n, IsProb (q n x)) ∧
      (∀ n, SuppSub (freq (n+1) x) (q n x)) ∧
      Tendsto (fun n => ε n x) atTop (𝓝 0) ∧
      (∀ n, PopLogLikValue (freq (n+1) x) p -
        PopLogLikValue (freq (n+1) x) (q n x) ≤ ε n x)) :
    ∀ᵐ x ∂streamMeasure p hp,
      Tendsto (fun n => ∑ w, |q n x w-p w|) atTop (𝓝 0) := by
  filter_upwards [h,ae_empirical_convergence p hp] with x hx hf
  obtain ⟨hq,hs,hε,ho⟩ := hx
  have hshift : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  exact approximate_law_consistency p (fun n => freq (n+1) x) (fun n => q n x)
    (fun n => ε n x) hp (fun n => freq_isProb _ (Nat.succ_pos n) x) hq
    (fun w => (hf w).comp hshift) hs hε ho

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
/-- The finite ordered log likelihood is exactly n times the empirical
weighted log score, with positivity on the observed support required
separately when interpreting the real logarithms. -/
theorem freq_log_score (n : ℕ) (hn : 0<n) (x : ℕ → W) (q : W → ℝ) :
    (n:ℝ)*PopLogLikValue (freq n x) q =
      ∑ i ∈ Finset.range n, Real.log (q (x i)) := by
  classical
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold PopLogLikValue
  rw [Finset.mul_sum]
  have heq (w : W) : (n:ℝ)*(freq n x w * Real.log (q w)) =
      ∑ i ∈ Finset.range n, (if x i=w then (1:ℝ) else 0)*Real.log (q w) := by
    rw [← Finset.sum_mul]
    unfold freq
    field_simp
  simp_rw [heq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul,one_mul,zero_mul]
  simp

/-- Raw sublinear-regret version of the iid read-law theorem. -/
theorem ae_log_regret_consistency (p : W → ℝ) (hp : IsPmf p)
    (q : ℕ → (ℕ → W) → W → ℝ) (ε : ℕ → (ℕ → W) → ℝ)
    (h : ∀ᵐ x ∂streamMeasure p hp,
      (∀ n, IsProb (q n x)) ∧
      (∀ n, SuppSub (freq (n+1) x) (q n x)) ∧
      Tendsto (fun n => ε n x / (n+1:ℝ)) atTop (𝓝 0) ∧
      (∀ n, (∑ i ∈ Finset.range (n+1), Real.log (p (x i))) -
        (∑ i ∈ Finset.range (n+1), Real.log (q n x (x i))) ≤ ε n x)) :
    ∀ᵐ x ∂streamMeasure p hp,
      Tendsto (fun n => ∑ w, |q n x w-p w|) atTop (𝓝 0) := by
  apply ae_approximate_law_consistency p hp q (fun n x => ε n x / (n+1:ℝ))
  filter_upwards [h] with x hx
  obtain ⟨hq,hs,hε,ho⟩ := hx
  refine ⟨hq,hs,hε,fun n => ?_⟩
  have hn := Nat.succ_pos n
  have hp' : (0:ℝ)<n+1 := by positivity
  have hb := ho n
  rw [← freq_log_score _ hn x p, ← freq_log_score _ hn x (q n x)] at hb
  apply (le_div_iff₀ hp').mpr
  push_cast at hb
  linarith

#print axioms ae_log_regret_consistency
#print axioms ae_approximate_law_consistency
#print axioms ae_empirical_convergence
end AssemblyP1.ConceptualIidLaw
