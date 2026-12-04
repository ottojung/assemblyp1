import AssemblyP1.PopulationGibbs
import AssemblyP1.FiniteReadRecovery

/-! Approximate likelihood optimization identifies a finite read law
without needing a finite family of genome candidates. The deterministic
convergence theorem assumes convergent empirical frequencies; the paper
uses the iid strong law to establish that assumption. -/
namespace AssemblyP1.ConceptualReadLaw
open PopulationGibbs FiniteReadRecovery
open Finset Filter
open scoped BigOperators Classical Topology

variable {W : Type} [Fintype W]

omit [Fintype W] in
theorem log_term_ge_sqrt (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (h : 0<a → 0<b) :
    2*(a-Real.sqrt (a*b)) ≤ a*Real.log a-a*Real.log b := by
  by_cases hz : a=0
  · simp [hz]
  have hap : 0<a := lt_of_le_of_ne ha (Ne.symm hz)
  have hbp := h hap
  have hs : 0 < Real.sqrt (b/a) := Real.sqrt_pos.2 (div_pos hbp hap)
  have hl := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt (div_nonneg hb ha), Real.log_div hbp.ne' hap.ne'] at hl
  have heq : a * Real.sqrt (b/a) = Real.sqrt (a*b) := by
    have h₁ : (a*Real.sqrt (b/a))^2 = a*b := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hb ha)]
      field_simp
    have h₂ : (Real.sqrt (a*b))^2 = a*b := Real.sq_sqrt (mul_nonneg ha hb)
    have h₃ : 0≤a*Real.sqrt (b/a) := mul_nonneg ha (Real.sqrt_nonneg _)
    have h₄ := Real.sqrt_nonneg (a*b)
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hl (show 0≤2*a by positivity)
  nlinarith [heq]

/-- Squared Hellinger distance (without the factor 1/2) is at most
the relative entropy when the likelihood is finite on the observed support. -/
theorem hellinger_sq_le_log_gap (p q : W → ℝ) (hp : IsProb p) (hq : IsProb q)
    (hs : SuppSub p q) :
    (∑ w, (Real.sqrt (p w)-Real.sqrt (q w))^2) ≤
      PopLogLikValue p p - PopLogLikValue p q := by
  rw [hellinger_sq_identity p q hp.1 hq.1 hp.2 hq.2]
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset W))
    (fun w _ => log_term_ge_sqrt (p w) (q w) (hp.1 w) (hq.1 w) (hs w))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp.2] at hh
  unfold hellinger PopLogLikValue
  rw [Finset.sum_sub_distrib] at hh
  linarith

/-- A deterministic consistency result for any sequence of candidate laws,
using only finite support, empirical convergence and asymptotically
nonnegative per-read relative likelihood. No restriction on candidates. -/
theorem approximate_law_consistency
    (p : W → ℝ) (pHat q : ℕ → W → ℝ) (ε : ℕ → ℝ)
    (hp : IsProb p) (hh : ∀ n, IsProb (pHat n)) (hq : ∀ n, IsProb (q n))
    (hconv : ∀ w, Tendsto (fun n => pHat n w) atTop (𝓝 (p w)))
    (hs : ∀ n, SuppSub (pHat n) (q n))
    (hε : Tendsto ε atTop (𝓝 0))
    (hopt : ∀ n, PopLogLikValue (pHat n) p - PopLogLikValue (pHat n) (q n) ≤ ε n) :
    Tendsto (fun n => ∑ w, |q n w-p w|) atTop (𝓝 0) := by
  have hlog1 (w : W) : Tendsto (fun n => pHat n w * Real.log (pHat n w)) atTop
      (𝓝 (p w * Real.log (p w))) :=
    (Real.continuous_mul_log.continuousAt.tendsto).comp (hconv w)
  have hlog2 (w : W) : Tendsto (fun n => pHat n w * Real.log (p w)) atTop
      (𝓝 (p w * Real.log (p w))) := (hconv w).mul tendsto_const_nhds
  have hgap : Tendsto (fun n => PopLogLikValue (pHat n) (pHat n) -
      PopLogLikValue (pHat n) p + ε n) atTop (𝓝 0) := by
    have ht1 := tendsto_finsetSum (s := (Finset.univ : Finset W)) (fun w _ => hlog1 w)
    have ht2 := tendsto_finsetSum (s := (Finset.univ : Finset W)) (fun w _ => hlog2 w)
    simpa only [PopLogLikValue, sub_self, zero_add] using (ht1.sub ht2).add hε
  have hsq (w : W) : Tendsto (fun n => (Real.sqrt (pHat n w)-Real.sqrt (q n w))^2)
      atTop (𝓝 0) := by
    apply squeeze_zero (g := fun n => PopLogLikValue (pHat n) (pHat n) - PopLogLikValue (pHat n) p + ε n)
    · intro n
      positivity
    · intro n
      have hle : (Real.sqrt (pHat n w)-Real.sqrt (q n w))^2 ≤
        ∑ v : W, (Real.sqrt (pHat n v)-Real.sqrt (q n v))^2 :=
        Finset.single_le_sum (fun v _ => sq_nonneg (Real.sqrt (pHat n v)-Real.sqrt (q n v))) (Finset.mem_univ w)
      have hgapn := hellinger_sq_le_log_gap (pHat n) (q n) (hh n) (hq n) (hs n)
      linarith [hopt n]
    · exact hgap
  have hqconv (w : W) : Tendsto (fun n => q n w) atTop (𝓝 (p w)) := by
    have hdiff := Real.continuous_sqrt.continuousAt.tendsto.comp (hsq w)
    have habs : Tendsto (fun n => |Real.sqrt (pHat n w)-Real.sqrt (q n w)|)
        atTop (𝓝 0) := by
      change Tendsto (fun n => Real.sqrt ((Real.sqrt (pHat n w)-Real.sqrt (q n w))^2)) atTop (𝓝 (Real.sqrt 0)) at hdiff
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hdiff
    have hd : Tendsto (fun n => Real.sqrt (pHat n w)-Real.sqrt (q n w)) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      exact habs
    have hhconv := Real.continuous_sqrt.continuousAt.tendsto.comp (hconv w)
    have hsqconv : Tendsto (fun n => Real.sqrt (q n w)) atTop (𝓝 (Real.sqrt (p w))) := by
      convert hhconv.sub hd using 1
      · funext n
        simp only [Function.comp_apply]
        ring
      · simp
    have hr := hsqconv.pow 2
    have heq : (fun n => Real.sqrt (q n w)^2) = (fun n => q n w) := by
      funext n
      exact Real.sq_sqrt ((hq n).1 w)
    rw [heq, Real.sq_sqrt (hp.1 w)] at hr
    exact hr
  have hterm (w : W) : Tendsto (fun n => |q n w-p w|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using ((hqconv w).sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => p w) atTop (𝓝 (p w)))).abs
  simpa using (tendsto_finsetSum (s := (Finset.univ : Finset W)) (fun w _ => hterm w))

#print axioms hellinger_sq_le_log_gap
#print axioms approximate_law_consistency
end AssemblyP1.ConceptualReadLaw
