import AssemblyP1.Noisy5BLUpperConcentration
import AssemblyP1.Noisy5AdjacentLower
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Per-query Bernstein tail for the `B = L` upper bound at 5% noise (#506 milestone 3)

This module kernel-checks the finite Bernstein inequality used in
`docs/research/full-read-nstar-sharp-506.md` §4.1, in the repository's
`eventProb` model, and applies it to the per-query statistic of the
`B = L` upper-bound concentration assembly
(`AssemblyP1.Noisy5BLUpperConcentration`, whose per-query tail `hper`
is otherwise an explicit hypothesis).

Proved here (kernel-checked, with no placeholders or new axioms):

* a self-contained finite Bernstein inequality: the mgf bound
  `E[e^{tY}] ≤ exp(σ²(e^{tM} − 1 − tM)/M²)` for a centred bounded
  variable (from the exponential series, no measure theory), the
  Bennett auxiliary inequality
  `(1+x)ln(1+x) − x ≥ x²/(2 + 2x/3)`, the Chernoff step, and the
  one- and two-sided tails
  `P(|∑Y| ≥ nε) ≤ 2·exp(−nε²/(2σ² + (2/3)Mε))`;
* the conditional discharge `per_query_tail_of_bound_var`: a centred
  per-query statistic with uniform bound `2·bernB1` and second-moment
  bound `bernV9/L`, at radius `1/(2L)`, satisfies exactly the
  per-query tail `2·exp(−n/(bernCB·L))` required by `hper` of
  `simultaneous_success_of_per_query`.

Remaining (stated precisely in the companion note
`docs/research/noisy5-bl-upper-tail-506.md`): the concrete per-query
statistic `T_{t,c}` in the `noisy5Law` model — its mean identity,
its uniform bound, and the variance assembly `Var(T) ≤ V₉/L`
(covariance counting over overlapping windows plus Cauchy–Schwarz) —
the formal query type and its `|Q| ≤ Qcnt L` bound, the §4.3
uniqueness theorem, and the §4.4 estimator. No estimator, runtime,
or milestone-2 claim is made here.
-/

namespace AssemblyP1.Noisy5BLTail

open Finset
open SourceFaithfulIs ResearchQuestions
open NoisyReadModel Noisy5ChannelAlgebra FiniteReadRecovery
open Noisy5BLUpperConcentration Noisy5AdjacentLower
open scoped BigOperators Classical

/-! ## Finite Bernstein inequality: exponential series toolkit -/

/-- Exponential of a real number as a convergent series. -/
theorem exp_eq_tsum_real (x : ℝ) : Real.exp x = ∑' n, x ^ n / (Nat.factorial n : ℝ) := by
  rw [Real.exp_eq_exp_ℝ]
  exact congrFun NormedSpace.exp_eq_tsum_div x

/-- A finite sum of summable families is summable. -/
theorem summable_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ℕ → ℝ)
    (hF : ∀ i ∈ s, Summable (F i)) :
    Summable (fun k => ∑ i ∈ s, F i k) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hFa : Summable (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, Summable (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have h1 : (fun k => ∑ i ∈ insert a s, F i k) = (fun k => F a k + ∑ i ∈ s, F i k) := by
      funext k
      exact Finset.sum_insert ha
    rw [h1]
    exact hFa.add (ih hFs)

/-- Interchange of a finite sum and a `tsum` (induction on the finset). -/
theorem tsum_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ℕ → ℝ)
    (hF : ∀ i ∈ s, Summable (F i)) :
    (∑' k, ∑ i ∈ s, F i k) = ∑ i ∈ s, ∑' k, F i k := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hFa : Summable (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, Summable (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum : Summable (fun k => ∑ i ∈ s, F i k) :=
      summable_finset_sum' s _ hFs
    have e1 : (∑' k, ∑ i ∈ insert a s, F i k) = ∑' k, (F a k + ∑ i ∈ s, F i k) := by
      apply tsum_congr
      intro k
      exact Finset.sum_insert ha
    rw [e1, hFa.tsum_add hsum, Finset.sum_insert ha, ih hFs]

/-- Exact weighted exponential moment of a sum of iid draws (same proof as
`FiniteCategoricalHoeffding.tuple_mgf`, kept finite to avoid whole-library
imports). -/
theorem tuple_mgf_fin {W : Type*} [Fintype W] (p X : W → ℝ) (n : ℕ) (t : ℝ) :
    (∑ r : Fin n → W, tupleLikelihood p n r *
      Real.exp (t * ∑ i, X (r i))) =
      (∑ w, p w * Real.exp (t * X w)) ^ n := by
  classical
  simp_rw [tupleLikelihood, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset W))
    (fun _ w => p w * Real.exp (t * X w))
  rw [Fintype.piFinset_univ] at h
  simpa using h.symm

/-- Higher centred moments are controlled by the variance: for `2 ≤ k`,
`|E[Y^k]| ≤ E[Y²] · M^(k−2)` when `|Y| ≤ M`. -/
theorem moment_pow_abs_le {W : Type*} [Fintype W] (p Y : W → ℝ) (hp : IsPmf p)
    (M : ℝ) (hY : ∀ w, |Y w| ≤ M) (k : ℕ) (hk : 2 ≤ k) :
    |∑ w, p w * (Y w) ^ k| ≤ (∑ w, p w * (Y w) ^ 2) * M ^ (k - 2) := by
  classical
  have hMnn : ∀ w, 0 ≤ M := fun w => le_trans (abs_nonneg _) (hY w)
  calc |∑ w, p w * (Y w) ^ k|
      ≤ ∑ w, |p w * (Y w) ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w, (p w * (Y w) ^ 2) * M ^ (k - 2) := by
        apply Finset.sum_le_sum
        intro w _
        have hsplit : |Y w| ^ k = (Y w) ^ 2 * |Y w| ^ (k - 2) := by
          rw [← sq_abs (Y w), ← pow_add]
          congr 2
          omega
        rw [abs_mul, abs_of_nonneg (hp.1 w), abs_pow, hsplit]
        have hle : |Y w| ^ (k - 2) ≤ M ^ (k - 2) :=
          pow_le_pow_left₀ (abs_nonneg _) (hY w) _
        calc p w * ((Y w) ^ 2 * |Y w| ^ (k - 2))
            = (p w * (Y w) ^ 2) * |Y w| ^ (k - 2) := by ring
          _ ≤ (p w * (Y w) ^ 2) * M ^ (k - 2) :=
              mul_le_mul_of_nonneg_left hle
                (mul_nonneg (hp.1 w) (sq_nonneg _))
    _ = (∑ w, p w * (Y w) ^ 2) * M ^ (k - 2) := (Finset.sum_mul _ _ _).symm

/-- The mgf bound behind Bernstein: for a centred variable bounded by `M`,
`E[e^{tY}] ≤ exp(σ² (e^{tM} − 1 − tM)/M²)`, from the exponential series. -/
theorem mgf_bernstein_bound {W : Type*} [Fintype W] (p Y : W → ℝ) (hp : IsPmf p)
    (hmean : ∑ w, p w * Y w = 0) (M : ℝ) (hM : 0 < M) (hY : ∀ w, |Y w| ≤ M)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ w, p w * Real.exp (t * Y w)) ≤
      Real.exp (((∑ w, p w * (Y w) ^ 2) * (Real.exp (t * M) - 1 - t * M)) / M ^ 2) := by
  classical
  set σ2 := ∑ w, p w * (Y w) ^ 2 with hσ2def
  have hσ2nn : 0 ≤ σ2 := Finset.sum_nonneg (fun w _ =>
    mul_nonneg (hp.1 w) (sq_nonneg _))
  have hMne : M ≠ 0 := ne_of_gt hM
  -- The moment series is summable and equals the mgf.
  have hmom_bound : ∀ k : ℕ, |∑ w, p w * (Y w) ^ k| ≤ M ^ k := by
    intro k
    calc |∑ w, p w * (Y w) ^ k|
        ≤ ∑ w, |p w * (Y w) ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w, p w * M ^ k := by
          apply Finset.sum_le_sum
          intro w _
          rw [abs_mul, abs_of_nonneg (hp.1 w), abs_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hY w) k) (hp.1 w)
      _ = M ^ k := by rw [← Finset.sum_mul, hp.2, one_mul]
  have hsumm : Summable (fun k : ℕ => (t ^ k / (Nat.factorial k : ℝ)) * (∑ w, p w * (Y w) ^ k)) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (t * M)) ?_
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg ht,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ ((Nat.factorial k : ℕ) : ℝ))]
    calc t ^ k / (Nat.factorial k : ℝ) * |∑ w, p w * (Y w) ^ k|
        ≤ t ^ k / (Nat.factorial k : ℝ) * M ^ k :=
          mul_le_mul_of_nonneg_left (hmom_bound k)
            (div_nonneg (pow_nonneg ht k) (by positivity))
      _ = (t * M) ^ k / (Nat.factorial k : ℝ) := by rw [mul_pow]; ring
  have step1 : (∑ w, p w * Real.exp (t * Y w)) =
      ∑' k : ℕ, (t ^ k / (Nat.factorial k : ℝ)) * (∑ w, p w * (Y w) ^ k) := by
    calc (∑ w, p w * Real.exp (t * Y w))
        = ∑ w, ∑' k : ℕ, p w * ((t * Y w) ^ k / (Nat.factorial k : ℝ)) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [exp_eq_tsum_real, tsum_mul_left]
      _ = ∑' k : ℕ, ∑ w, p w * ((t * Y w) ^ k / (Nat.factorial k : ℝ)) :=
          (tsum_finset_sum Finset.univ _ (fun w _ =>
            (Real.summable_pow_div_factorial (t * Y w)).mul_left _)).symm
      _ = ∑' k : ℕ, (t ^ k / (Nat.factorial k : ℝ)) * (∑ w, p w * (Y w) ^ k) := by
          apply tsum_congr
          intro k
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          rw [mul_pow]
          ring
  -- Split off the `k = 0` and `k = 1` terms.
  have hsplit : (∑' k : ℕ, (t ^ k / (Nat.factorial k : ℝ)) * (∑ w, p w * (Y w) ^ k))
      = 1 + ∑' k : ℕ, (t ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) * (∑ w, p w * (Y w) ^ (k + 2)) := by
    rw [← hsumm.sum_add_tsum_nat_add 2]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [hp.2, hmean]
  -- Bound the tail termwise.
  have htail_summ : Summable (fun k : ℕ =>
      (t ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) * (∑ w, p w * (Y w) ^ (k + 2))) :=
    (summable_nat_add_iff 2).mpr hsumm
  have htail_bound : ∀ k : ℕ,
      (t ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) * (∑ w, p w * (Y w) ^ (k + 2)) ≤
        σ2 * ((t * M) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) / M ^ 2 := by
    intro k
    have hle := moment_pow_abs_le p Y hp M hY (k + 2) (by omega)
    have hk2 : k + 2 - 2 = k := by omega
    rw [hk2] at hle
    have hnn : (0:ℝ) ≤ t ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) :=
      div_nonneg (pow_nonneg ht _) (by positivity)
    have habs : (t ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) * (∑ w, p w * (Y w) ^ (k + 2)) ≤
        (t ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) * |∑ w, p w * (Y w) ^ (k + 2)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hnn
    refine habs.trans ?_
    calc (t ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) * |∑ w, p w * (Y w) ^ (k + 2)|
        ≤ (t ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) * (σ2 * M ^ k) :=
          mul_le_mul_of_nonneg_left hle hnn
      _ = σ2 * ((t * M) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) / M ^ 2 := by
          have hF : ((Nat.factorial (k + 2) : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [mul_pow]
          field_simp
          ring
  have hRhs_summ : Summable (fun k : ℕ =>
      σ2 * ((t * M) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) / M ^ 2) := by
    apply Summable.div_const
    apply Summable.mul_left
    exact (summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial _)
  have hrange : (∑ i ∈ Finset.range 2, (t*M)^i/((Nat.factorial i : ℕ):ℝ)) = 1 + t*M := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, div_one]
  have htail_tsum : (∑' k : ℕ, σ2 * ((t * M) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) / M ^ 2) =
      σ2 * (Real.exp (t * M) - 1 - t * M) / M ^ 2 := by
    have h2 := (Real.summable_pow_div_factorial (t * M)).sum_add_tsum_nat_add 2
    rw [← exp_eq_tsum_real] at h2
    rw [hrange] at h2
    have htail : (∑' i, (t*M)^(i+2)/(((Nat.factorial (i+2) : ℕ)):ℝ))
        = Real.exp (t * M) - 1 - t * M := by linarith [h2]
    calc (∑' k : ℕ, σ2 * ((t * M) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) / M ^ 2)
        = (σ2 / M ^ 2) * (∑' k : ℕ, (t * M) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro k
          ring
      _ = σ2 * (Real.exp (t * M) - 1 - t * M) / M ^ 2 := by rw [htail]; ring
  calc (∑ w, p w * Real.exp (t * Y w))
      = 1 + ∑' k : ℕ, (t ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) *
          (∑ w, p w * (Y w) ^ (k + 2)) := by rw [step1, hsplit]
    _ ≤ 1 + ∑' k : ℕ, σ2 * ((t * M) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) / M ^ 2 := by
        have h := htail_summ.tsum_le_tsum htail_bound hRhs_summ
        linarith
    _ = 1 + σ2 * (Real.exp (t * M) - 1 - t * M) / M ^ 2 := by rw [htail_tsum]
    _ ≤ Real.exp (σ2 * (Real.exp (t * M) - 1 - t * M) / M ^ 2) := by
        rw [add_comm (1 : ℝ) _]
        exact Real.add_one_le_exp _

/-! ## Bennett auxiliary inequality -/

/-- Derivative of `log(1+y) − y(1+y/6)/((1+y/3)(1+y/3))`. -/
theorem aux_g_hasDerivAt (y : ℝ) (hy : 0 ≤ y) :
    HasDerivAt (fun z : ℝ => Real.log (1 + z) - z * (1 + z / 6) / ((1 + z / 3) * (1 + z / 3)))
      (1 / (1 + y) - 1 / (((1 + y / 3) * (1 + y / 3)) * (1 + y / 3))) y := by
  have h1 : (1 : ℝ) + y ≠ 0 := ne_of_gt (by linarith)
  have h3 : (1 : ℝ) + y / 3 ≠ 0 := ne_of_gt (by linarith)
  have hlin : HasDerivAt (fun z : ℝ => (1 : ℝ) + z) 1 y :=
    HasDerivAt.const_add 1 (hasDerivAt_id' y)
  have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + y)) y :=
    hlin.log h1
  have hnum : HasDerivAt (fun z : ℝ => z * (1 + z / 6)) (1 * (1 + y / 6) + y * (1 / 6)) y := by
    have hid : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id' y
    have h2 : HasDerivAt (fun z : ℝ => 1 + z / 6) (1 / 6) y :=
      HasDerivAt.const_add 1 ((hasDerivAt_id' y).div_const 6)
    exact hid.mul h2
  have hden : HasDerivAt (fun z : ℝ => (1 + z / 3) * (1 + z / 3))
      ((1 / 3) * (1 + y / 3) + (1 + y / 3) * (1 / 3)) y := by
    have h2 : HasDerivAt (fun z : ℝ => (1 : ℝ) + z / 3) (1 / 3) y :=
      HasDerivAt.const_add 1 ((hasDerivAt_id' y).div_const 3)
    exact h2.mul h2
  have h3ne : ((1 + y / 3) * (1 + y / 3)) ≠ 0 := mul_ne_zero h3 h3
  have hcube_ne : (((1 + y / 3) * (1 + y / 3)) * (1 + y / 3)) ≠ 0 :=
    mul_ne_zero h3ne h3
  have hsq_ne : (((1 + y / 3) * (1 + y / 3)) ^ 2) ≠ 0 := pow_ne_zero 2 h3ne
  have hrat : HasDerivAt (fun z : ℝ => z * (1 + z / 6) / ((1 + z / 3) * (1 + z / 3)))
      (1 / (((1 + y / 3) * (1 + y / 3)) * (1 + y / 3))) y := by
    have h := hnum.div hden h3ne
    convert h using 1
    field_simp
    ring
  exact hlog.sub hrat

theorem aux_g_nonneg (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ Real.log (1 + x) - x * (1 + x / 6) / ((1 + x / 3) * (1 + x / 3)) := by
  have hdiff : DifferentiableOn ℝ
      (fun z : ℝ => Real.log (1 + z) - z * (1 + z / 6) / ((1 + z / 3) * (1 + z / 3)))
      (Set.Icc 0 x) := by
    intro y hy
    have hy0 : (0:ℝ) ≤ y := (Set.mem_Icc.mp hy).1
    exact (aux_g_hasDerivAt y hy0).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn
      (fun z : ℝ => Real.log (1 + z) - z * (1 + z / 6) / ((1 + z / 3) * (1 + z / 3)))
      (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (𝕜 := ℝ) 0 x)
      hdiff.continuousOn (hdiff.mono interior_subset)
    intro y hy
    have hyI : y ∈ Set.Icc (0:ℝ) x := interior_subset hy
    have hy0 : (0:ℝ) ≤ y := hyI.1
    have hderiv : deriv (fun z : ℝ => Real.log (1 + z) -
        z * (1 + z / 6) / ((1 + z / 3) * (1 + z / 3))) y =
        1 / (1 + y) - 1 / ((((1 + y / 3) * (1 + y / 3))) * (1 + y / 3)) :=
      (aux_g_hasDerivAt y hy0).deriv
    rw [hderiv]
    have hcube : (1 : ℝ) + y ≤ (((1 + y / 3) * (1 + y / 3))) * (1 + y / 3) := by
      have he : (((1 + y / 3) * (1 + y / 3))) * (1 + y / 3)
          = 1 + y + y ^ 2 / 3 + y ^ 3 / 27 := by ring
      have hnn : (0:ℝ) ≤ y ^ 2 / 3 + y ^ 3 / 27 := by positivity
      linarith [he]
    have hpos1 : (0 : ℝ) < 1 + y := by linarith
    have hle : (1 : ℝ) / ((((1 + y / 3) * (1 + y / 3))) * (1 + y / 3)) ≤ 1 / (1 + y) :=
      one_div_le_one_div_of_le hpos1 hcube
    exact sub_nonneg.mpr hle
  have h := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simpa using h

/-- Derivative of `(1+y)log(1+y) − y − (z*z)/(2+2z/3)`; it equals the
Padé-type expression of `aux_g_nonneg`, hence is nonnegative for `y ≥ 0`. -/
theorem aux_f_hasDerivAt (y : ℝ) (hy : 0 ≤ y) :
    HasDerivAt (fun z : ℝ => (1 + z) * Real.log (1 + z) - z - (z * z) / (2 + 2 * z / 3))
      ((1 * Real.log (1 + y) + (1 + y) * (1 / (1 + y)) - 1) - y * (1 + y / 6) / ((1 + y / 3) * (1 + y / 3))) y := by
  have h1 : (1 : ℝ) + y ≠ 0 := ne_of_gt (by linarith)
  have h2 : (2 : ℝ) + 2 * y / 3 ≠ 0 := ne_of_gt (by linarith)
  have h3 : (1 : ℝ) + y / 3 ≠ 0 := ne_of_gt (by linarith)
  have h3ne : ((1 + y / 3) * (1 + y / 3)) ≠ 0 := mul_ne_zero h3 h3
  have hlin : HasDerivAt (fun z : ℝ => (1 : ℝ) + z) 1 y :=
    HasDerivAt.const_add 1 (hasDerivAt_id' y)
  have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + y)) y :=
    hlin.log h1
  have hprod : HasDerivAt (fun z : ℝ => (1 + z) * Real.log (1 + z))
      (1 * Real.log (1 + y) + (1 + y) * (1 / (1 + y))) y :=
    hlin.mul hlog
  have hid : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id' y
  have hnum2 : HasDerivAt (fun z : ℝ => z * z) (1 * y + y * 1) y := hid.mul hid
  have h2base : HasDerivAt (fun z : ℝ => 2 * z) (2 * 1) y :=
    HasDerivAt.const_mul 2 hid
  have h2mid : HasDerivAt (fun z : ℝ => (2 * z) / 3) ((2 * 1) / 3) y :=
    h2base.div_const 3
  have hden2 : HasDerivAt (fun z : ℝ => 2 + 2 * z / 3) ((2 * 1) / 3) y :=
    HasDerivAt.const_add 2 h2mid
  have hrat2 : HasDerivAt (fun z : ℝ => (z * z) / (2 + 2 * z / 3))
      ((y * (1 + y / 6)) / (((1 + y / 3) * (1 + y / 3)))) y := by
    have h := hnum2.div hden2 h2
    convert h using 1
    field_simp
    ring
  exact (hprod.sub hid).sub hrat2

theorem aux_f_nonneg (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (1 + x) * Real.log (1 + x) - x - (x * x) / (2 + 2 * x / 3) := by
  have hdiff : DifferentiableOn ℝ
      (fun z : ℝ => (1 + z) * Real.log (1 + z) - z - (z * z) / (2 + 2 * z / 3))
      (Set.Icc 0 x) := by
    intro y hy
    have hy0 : (0:ℝ) ≤ y := (Set.mem_Icc.mp hy).1
    exact (aux_f_hasDerivAt y hy0).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn
      (fun z : ℝ => (1 + z) * Real.log (1 + z) - z - (z * z) / (2 + 2 * z / 3))
      (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (𝕜 := ℝ) 0 x)
      hdiff.continuousOn (hdiff.mono interior_subset)
    intro y hy
    have hyI : y ∈ Set.Icc (0:ℝ) x := interior_subset hy
    have hy0 : (0:ℝ) ≤ y := hyI.1
    have hderiv : deriv (fun z : ℝ => (1 + z) * Real.log (1 + z) - z - (z * z) / (2 + 2 * z / 3)) y =
        Real.log (1 + y) - y * (1 + y / 6) / ((1 + y / 3) * (1 + y / 3)) := by
      have h1 : (1:ℝ) + y ≠ 0 := ne_of_gt (by linarith [hy0])
      have e1 : (1:ℝ) * Real.log (1 + y) + (1 + y) * (1 / (1 + y)) - 1
          = Real.log (1 + y) := by
        field_simp
        ring
      have h := (aux_f_hasDerivAt y hy0).deriv
      rw [e1] at h
      exact h
    rw [hderiv]
    exact aux_g_nonneg _ hy0
  have h := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simpa using h

/-- Bennett auxiliary inequality: `(1+x)ln(1+x) − x ≥ x²/(2 + 2x/3)` for `x > 0`. -/
theorem bennett_aux (x : ℝ) (hx : 0 < x) :
    x ^ 2 / (2 + 2 * x / 3) ≤ (1 + x) * Real.log (1 + x) - x := by
  have h := aux_f_nonneg x hx.le
  have e : x ^ 2 / (2 + 2 * x / 3) = (x * x) / (2 + 2 * x / 3) := by ring
  rw [e]
  linarith [h]

/-- The `eventProb` of any event is at most one. -/
theorem eventProb_le_one {W : Type*} [Fintype W] (p : W → ℝ) (n : ℕ) (hp : IsPmf p)
    (E : (Fin n → W) → Prop) [DecidablePred E] : eventProb p n E ≤ 1 := by
  classical
  unfold eventProb
  calc (∑ r : Fin n → W, (if E r then tupleLikelihood p n r else 0))
      ≤ ∑ r : Fin n → W, tupleLikelihood p n r := by
        apply Finset.sum_le_sum
        intro r _
        split_ifs with h
        · exact le_rfl
        · exact tupleLikelihood_nonneg p n r hp.1
    _ = 1 := by rw [sum_tupleLikelihood, hp.2, one_pow]

/-- Finite two-event union bound for `eventProb`. -/
theorem eventProb_union_le {W : Type*} [Fintype W] (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (n : ℕ)
    (E₁ E₂ : (Fin n → W) → Prop) [DecidablePred E₁] [DecidablePred E₂]
    [DecidablePred (fun r => E₁ r ∨ E₂ r)] :
    eventProb p n (fun r => E₁ r ∨ E₂ r) ≤ eventProb p n E₁ + eventProb p n E₂ := by
  classical
  unfold eventProb
  have hpt : ∀ r : Fin n → W,
      (if E₁ r ∨ E₂ r then tupleLikelihood p n r else 0)
        ≤ (if E₁ r then tupleLikelihood p n r else 0) +
          (if E₂ r then tupleLikelihood p n r else 0) := by
    intro r
    have hL := tupleLikelihood_nonneg p n r hp
    by_cases h1 : E₁ r
    · by_cases h2 : E₂ r
      · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_left h2]
        linarith
      · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2]
        linarith
    · by_cases h2 : E₂ r
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2]
        linarith
      · rw [ite_eq_right (by simp [h1, h2]), ite_eq_right h1, ite_eq_right h2]
        linarith
  calc (∑ r : Fin n → W, (if E₁ r ∨ E₂ r then tupleLikelihood p n r else 0))
      ≤ ∑ r : Fin n → W, ((if E₁ r then tupleLikelihood p n r else 0) +
          (if E₂ r then tupleLikelihood p n r else 0)) :=
        Finset.sum_le_sum (fun r _ => hpt r)
    _ = (∑ r : Fin n → W, (if E₁ r then tupleLikelihood p n r else 0)) +
        (∑ r : Fin n → W, (if E₂ r then tupleLikelihood p n r else 0)) :=
        Finset.sum_add_distrib

/-- The Chernoff bound from a one-step mgf bound (Markov plus independence). -/
theorem chernoff_of_mgf {W : Type*} [Fintype W] (p Y : W → ℝ) (hp : IsPmf p)
    (n : ℕ) (ε A t : ℝ) (ht : 0 ≤ t)
    (hmgf : (∑ w, p w * Real.exp (t * Y w)) ≤ Real.exp A) :
    eventProb p n (fun r => (n : ℝ) * ε ≤ ∑ i, Y (r i))
      ≤ Real.exp ((n : ℝ) * A - t * ((n : ℝ) * ε)) := by
  classical
  have hterm : ∀ r : Fin n → W,
      (if (n : ℝ) * ε ≤ ∑ i, Y (r i) then tupleLikelihood p n r else 0) ≤
      tupleLikelihood p n r * Real.exp (t * ∑ i, Y (r i)) /
        Real.exp (t * ((n : ℝ) * ε)) := by
    intro r
    have hnn := tupleLikelihood_nonneg p n r hp.1
    split_ifs with h
    · apply (le_div_iff₀ (Real.exp_pos _)).mpr
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)) hnn
    · positivity
  unfold eventProb
  calc _ ≤ ∑ r : Fin n → W, tupleLikelihood p n r *
        Real.exp (t * ∑ i, Y (r i)) / Real.exp (t * ((n : ℝ) * ε)) :=
      Finset.sum_le_sum (fun r _ => hterm r)
    _ = (∑ w, p w * Real.exp (t * Y w)) ^ n /
        Real.exp (t * ((n : ℝ) * ε)) := by rw [← Finset.sum_div, tuple_mgf_fin]
    _ ≤ (Real.exp A) ^ n / Real.exp (t * ((n : ℝ) * ε)) := by
        apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
        apply pow_le_pow_left₀
        · exact Finset.sum_nonneg (fun w _ => mul_nonneg (hp.1 w) (Real.exp_pos _).le)
        · exact hmgf
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_sub]

/-- Optimising `t` gives the Bernstein exponent: with
`t = ln(1 + Mε/σ²)/M`, the Chernoff exponent is at most
`−ε²/(2σ² + 2Mε/3)`. -/
theorem bernstein_exponent_opt (M σ2 ε : ℝ) (hM : 0 < M) (hσ2 : 0 < σ2) (hε : 0 < ε) (t : ℝ)
    (ht : t = Real.log (1 + M * ε / σ2) / M) :
    σ2 * (Real.exp (t * M) - 1 - t * M) / M ^ 2 - t * ε
      ≤ -(ε ^ 2 / (2 * σ2 + 2 * M * ε / 3)) := by
  have hMne : M ≠ 0 := ne_of_gt hM
  have hσ2ne : σ2 ≠ 0 := ne_of_gt hσ2
  have hxpos : (0:ℝ) < M * ε / σ2 := div_pos (mul_pos hM hε) hσ2
  have h1 : (0:ℝ) < 1 + M * ε / σ2 := by linarith
  have hD : (0:ℝ) < 2 * σ2 + 2 * M * ε / 3 := by
    have h1' : (0:ℝ) < M * ε := mul_pos hM hε
    have h2 : (0:ℝ) ≤ 2 * M * ε / 3 := by positivity
    linarith [hσ2, h1']
  have hDne : (2:ℝ) * σ2 + 2 * M * ε / 3 ≠ 0 := ne_of_gt hD
  have h23 : (0:ℝ) < 2 + 2 * (M * ε / σ2) / 3 := by
    have := hxpos
    linarith
  have h23ne : (2:ℝ) + 2 * (M * ε / σ2) / 3 ≠ 0 := ne_of_gt h23
  have hlog : Real.exp (t * M) = 1 + M * ε / σ2 := by
    have htm : t * M = Real.log (1 + M * ε / σ2) := by rw [ht]; field_simp
    rw [htm]
    exact Real.exp_log h1
  have hben := bennett_aux (M * ε / σ2) hxpos
  have hstar : ε ^ 2 / (2 * σ2 + 2 * M * ε / 3)
      ≤ ((σ2 + M * ε) * Real.log (1 + M * ε / σ2) - M * ε) / M ^ 2 := by
    have e1 : (1 + M * ε / σ2) * Real.log (1 + M * ε / σ2) - M * ε / σ2
        = ((σ2 + M * ε) * Real.log (1 + M * ε / σ2) - M * ε) / σ2 := by
      field_simp
    rw [e1] at hben
    have hnn : (0:ℝ) ≤ σ2 / M ^ 2 :=
      div_nonneg hσ2.le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hben hnn
    have eL : σ2 / M ^ 2 * ((M * ε / σ2) ^ 2 / (2 + 2 * (M * ε / σ2) / 3))
        = ε ^ 2 / (2 * σ2 + 2 * M * ε / 3) := by
      field_simp
    have eR : σ2 / M ^ 2 * (((σ2 + M * ε) * Real.log (1 + M * ε / σ2) - M * ε) / σ2)
        = ((σ2 + M * ε) * Real.log (1 + M * ε / σ2) - M * ε) / M ^ 2 := by
      field_simp
    linarith [hmul, eL, eR]
  have hfin : σ2 * (Real.exp (t * M) - 1 - t * M) / M ^ 2 - t * ε
      = -(((σ2 + M * ε) * Real.log (1 + M * ε / σ2) - M * ε) / M ^ 2) := by
    rw [hlog, ht]
    field_simp
    ring
  linarith [hfin, hstar]

/-- A one-sided finite Bernstein tail in the `eventProb` model. -/
theorem bernstein_one_sided {W : Type*} [Fintype W] (p Y : W → ℝ) (hp : IsPmf p)
    (hmean : ∑ w, p w * Y w = 0) (M σ2 : ℝ) (hM : 0 < M)
    (hY : ∀ w, |Y w| ≤ M) (hvar : ∑ w, p w * (Y w) ^ 2 ≤ σ2)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    eventProb p n (fun r => (n : ℝ) * ε ≤ ∑ i, Y (r i))
      ≤ Real.exp (-(n : ℝ) * ε ^ 2 / (2 * σ2 + 2 * M * ε / 3)) := by
  classical
  have hσ2nn : 0 ≤ (∑ w, p w * (Y w) ^ 2) :=
    Finset.sum_nonneg (fun w _ => mul_nonneg (hp.1 w) (sq_nonneg _))
  by_cases hσ2 : σ2 = 0
  · -- Degenerate case: `Y` vanishes on the support, so the bad event is null
    -- unless `n = 0`, in which case the bound is `1`.
    subst hσ2
    have hE0 : ∑ w, p w * (Y w) ^ 2 = 0 := le_antisymm hvar hσ2nn
    have hterm0 : ∀ w, p w * (Y w) ^ 2 = 0 := by
      intro w
      by_contra hne
      have hpos : 0 < p w * (Y w) ^ 2 :=
        lt_of_le_of_ne (mul_nonneg (hp.1 w) (sq_nonneg _)) (Ne.symm hne)
      have hle := Finset.single_le_sum
        (f := fun i => p i * (Y i) ^ 2)
        (fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)) (Finset.mem_univ w)
      rw [hE0] at hle
      linarith
    have hY0 : ∀ w, p w ≠ 0 → Y w = 0 := by
      intro w hpw
      have h := hterm0 w
      have h2 : (Y w) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h with h1 | h2
        · exact absurd h1 hpw
        · exact h2
      exact (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp h2
    by_cases hn : n = 0
    · subst hn
      refine (eventProb_le_one p 0 hp _).trans_eq ?_
      have hR : (-((0:ℕ):ℝ) * ε ^ 2 / (2 * (0:ℝ) + 2 * M * ε / 3)) = 0 := by
        norm_num
      rw [hR, Real.exp_zero]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hterm : ∀ r : Fin n → W,
          (if (n : ℝ) * ε ≤ ∑ i, Y (r i) then tupleLikelihood p n r else 0) = 0 := by
        intro r
        by_cases hE : (n : ℝ) * ε ≤ ∑ i, Y (r i)
        · rw [ite_eq_left hE]
          by_contra hL
          have hzero : ∀ i, Y (r i) = 0 := by
            intro i
            apply hY0
            intro hp0
            apply hL
            exact Finset.prod_eq_zero (Finset.mem_univ i) hp0
          have hsum : ∑ i, Y (r i) = 0 := by
            rw [Finset.sum_congr rfl (fun i _ => hzero i)]
            simp
          have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
          have hpos : (0:ℝ) < (n:ℝ) * ε := mul_pos hnpos hε
          linarith [hE, hsum]
        · rw [ite_eq_right hE]
      have hsum : eventProb p n (fun r => (n : ℝ) * ε ≤ ∑ i, Y (r i)) = 0 := by
        unfold eventProb
        exact Finset.sum_eq_zero (fun r _ => hterm r)
      rw [hsum]
      exact Real.exp_nonneg _
  · -- Positive variance proxy: optimise `t`.
    have hσ20 : (0:ℝ) ≤ σ2 := le_trans hσ2nn hvar
    have hσ2pos : 0 < σ2 := lt_of_le_of_ne hσ20 (Ne.symm hσ2)
    have ht0 : (0:ℝ) ≤ Real.log (1 + M * ε / σ2) / M :=
      div_nonneg (Real.log_nonneg (by linarith [div_pos (mul_pos hM hε) hσ2pos])) hM.le
    have hmgf := mgf_bernstein_bound p Y hp hmean M hM hY
      (Real.log (1 + M * ε / σ2) / M) ht0
    have hmgf2 : (∑ w, p w * Real.exp ((Real.log (1 + M * ε / σ2) / M) * Y w))
        ≤ Real.exp (σ2 * (Real.exp ((Real.log (1 + M * ε / σ2) / M) * M) - 1 - (Real.log (1 + M * ε / σ2) / M) * M) / M ^ 2) := by
      have hK : (0:ℝ) ≤ (Real.exp ((Real.log (1 + M * ε / σ2) / M) * M) - 1 - (Real.log (1 + M * ε / σ2) / M) * M) / M ^ 2 := by
        have h1' : (0:ℝ) ≤ Real.exp ((Real.log (1 + M * ε / σ2) / M) * M) - 1 - (Real.log (1 + M * ε / σ2) / M) * M := by
          have h := Real.add_one_le_exp ((Real.log (1 + M * ε / σ2) / M) * M)
          linarith
        exact div_nonneg h1' (by positivity)
      have hle : (∑ w, p w * (Y w) ^ 2) * ((Real.exp ((Real.log (1 + M * ε / σ2) / M) * M) - 1 - (Real.log (1 + M * ε / σ2) / M) * M) / M ^ 2)
          ≤ σ2 * ((Real.exp ((Real.log (1 + M * ε / σ2) / M) * M) - 1 - (Real.log (1 + M * ε / σ2) / M) * M) / M ^ 2) :=
        mul_le_mul_of_nonneg_right hvar hK
      have e1 : ((∑ w, p w * (Y w) ^ 2) * (Real.exp ((Real.log (1 + M * ε / σ2) / M) * M) - 1 - (Real.log (1 + M * ε / σ2) / M) * M)) / M ^ 2
          = (∑ w, p w * (Y w) ^ 2) * (((Real.exp ((Real.log (1 + M * ε / σ2) / M) * M) - 1 - (Real.log (1 + M * ε / σ2) / M) * M) / M ^ 2)) := by
        ring
      have e2 : σ2 * (((Real.exp ((Real.log (1 + M * ε / σ2) / M) * M) - 1 - (Real.log (1 + M * ε / σ2) / M) * M) / M ^ 2))
          = σ2 * (Real.exp ((Real.log (1 + M * ε / σ2) / M) * M) - 1 - (Real.log (1 + M * ε / σ2) / M) * M) / M ^ 2 := by
        ring
      rw [e1] at hmgf
      rw [← e2]
      exact hmgf.trans (Real.exp_le_exp.mpr hle)
    have hcher := chernoff_of_mgf p Y hp n ε _ (Real.log (1 + M * ε / σ2) / M) ht0 hmgf2
    have hopt := bernstein_exponent_opt M σ2 ε hM hσ2pos hε _ rfl
    have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hfin : (n:ℝ) * (σ2 * (Real.exp (Real.log (1 + M * ε / σ2) / M * M) - 1 - (Real.log (1 + M * ε / σ2) / M) * M) / M ^ 2)
        - (Real.log (1 + M * ε / σ2) / M) * ((n:ℝ) * ε)
        ≤ -((n:ℝ) * ε ^ 2 / (2 * σ2 + 2 * M * ε / 3)) := by
      have e1 : (n:ℝ) * (σ2 * (Real.exp (Real.log (1 + M * ε / σ2) / M * M) - 1 - (Real.log (1 + M * ε / σ2) / M) * M) / M ^ 2)
          - (Real.log (1 + M * ε / σ2) / M) * ((n:ℝ) * ε)
          = (n:ℝ) * (σ2 * (Real.exp (Real.log (1 + M * ε / σ2) / M * M) - 1 - (Real.log (1 + M * ε / σ2) / M) * M) / M ^ 2
            - (Real.log (1 + M * ε / σ2) / M) * ε) := by ring
      have e2 : -((n:ℝ) * ε ^ 2 / (2 * σ2 + 2 * M * ε / 3))
          = (n:ℝ) * (-(ε ^ 2 / (2 * σ2 + 2 * M * ε / 3))) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hopt hnn
    calc eventProb p n (fun r => (n : ℝ) * ε ≤ ∑ i, Y (r i))
        ≤ Real.exp ((n : ℝ) * (σ2 * (Real.exp (Real.log (1 + M * ε / σ2) / M * M) - 1 - (Real.log (1 + M * ε / σ2) / M) * M) / M ^ 2)
          - (Real.log (1 + M * ε / σ2) / M) * ((n : ℝ) * ε)) := hcher
      _ ≤ Real.exp (-(n : ℝ) * ε ^ 2 / (2 * σ2 + 2 * M * ε / 3)) := by
        apply Real.exp_le_exp.mpr
        have heq : (-((n:ℝ) * ε ^ 2 / (2 * σ2 + 2 * M * ε / 3)))
            = (-(n:ℝ) * ε ^ 2 / (2 * σ2 + 2 * M * ε / 3)) := by ring
        rw [heq] at hfin
        exact hfin


/-! ## Two-sided Bernstein tail -/

/-- A two-sided finite Bernstein tail for a centred bounded variable,
from the one-sided tail applied to `Y` and `-Y` plus the union bound. -/
theorem bernstein_two_sided {W : Type*} [Fintype W] (p Y : W → ℝ) (hp : IsPmf p)
    (hmean : ∑ w, p w * Y w = 0) (M σ2 : ℝ) (hM : 0 < M)
    (hY : ∀ w, |Y w| ≤ M) (hvar : ∑ w, p w * (Y w) ^ 2 ≤ σ2)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    eventProb p n (fun r => (n : ℝ) * ε ≤ |∑ i, Y (r i)|)
      ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * σ2 + 2 * M * ε / 3)) := by
  classical
  have hmeanN : ∑ w, p w * (-Y w) = 0 := by
    have e : (∑ w, p w * (-Y w)) = -∑ w, p w * Y w := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun w _ => by ring)
    rw [e, hmean, neg_zero]
  have hYN : ∀ w, |(-Y w)| ≤ M := fun w => by simpa using hY w
  have hvarN : ∑ w, p w * ((-Y w) ^ 2) ≤ σ2 := by simpa using hvar
  have h1 := bernstein_one_sided p Y hp hmean M σ2 hM hY hvar n ε hε
  have h2 := bernstein_one_sided p (fun w => -Y w) hp hmeanN M σ2 hM hYN hvarN n ε hε
  have hunion := eventProb_union_le p hp.1 n
    (fun r => (n : ℝ) * ε ≤ ∑ i, Y (r i))
    (fun r => (n : ℝ) * ε ≤ ∑ i, (fun w => -Y w) (r i))
  have hmono : eventProb p n (fun r => (n : ℝ) * ε ≤ |∑ i, Y (r i)|)
      ≤ eventProb p n (fun r => (n : ℝ) * ε ≤ ∑ i, Y (r i)
        ∨ (n : ℝ) * ε ≤ ∑ i, (fun w => -Y w) (r i)) := by
    unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    by_cases h : (n : ℝ) * ε ≤ |∑ i, Y (r i)|
    · have hneg : (∑ i, (fun w => -Y w) (r i)) = -(∑ i, Y (r i)) := by
        rw [← Finset.sum_neg_distrib]
      have hor : ((n : ℝ) * ε ≤ ∑ i, Y (r i))
          ∨ ((n : ℝ) * ε ≤ ∑ i, (fun w => -Y w) (r i)) := by
        have hcases := (le_abs.mp h)
        rcases hcases with hL | hR
        · exact Or.inl hL
        · exact Or.inr (by rw [hneg]; exact hR)
      rw [ite_eq_left h, ite_eq_left hor]
    · rw [ite_eq_right h]
      by_cases h12 : ((n : ℝ) * ε ≤ ∑ i, Y (r i))
          ∨ ((n : ℝ) * ε ≤ ∑ i, (fun w => -Y w) (r i))
      · rw [ite_eq_left h12]
        exact tupleLikelihood_nonneg p n r hp.1
      · rw [ite_eq_right h12]
  calc eventProb p n (fun r => (n : ℝ) * ε ≤ |∑ i, Y (r i)|)
      ≤ eventProb p n (fun r => (n : ℝ) * ε ≤ ∑ i, Y (r i)
          ∨ (n : ℝ) * ε ≤ ∑ i, (fun w => -Y w) (r i)) := hmono
    _ ≤ eventProb p n (fun r => (n : ℝ) * ε ≤ ∑ i, Y (r i))
          + eventProb p n (fun r => (n : ℝ) * ε ≤ ∑ i, (fun w => -Y w) (r i)) :=
        hunion
    _ ≤ Real.exp (-(n : ℝ) * ε ^ 2 / (2 * σ2 + 2 * M * ε / 3))
          + Real.exp (-(n : ℝ) * ε ^ 2 / (2 * σ2 + 2 * M * ε / 3)) :=
        add_le_add h1 h2
    _ = 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * σ2 + 2 * M * ε / 3)) := by
        ring

/-! ## Conditional discharge of `hper` at `B = L` -/

/-- `bernB1 > 0` (`α = 59/56`). -/
theorem bernB1_pos : 0 < bernB1 := by
  unfold bernB1 alpha5; positivity

/-- `bernV9 > 0`. -/
theorem bernV9_pos : 0 < bernV9 := by
  unfold bernV9 alpha5; positivity

/-- Conditional per-query tail: a centred statistic bounded by `2·B₁`
with second moment at most `V₉/L`, at radius `1/(2L)`, satisfies
exactly the `2·exp(−n/(C_B·L))` tail required by `hper` of
`simultaneous_success_of_per_query`. The mean identity, the uniform
bound, and the variance bound for the concrete `T_{t,c}` statistic
remain future work (see the companion note). -/
theorem per_query_tail_of_bound_var {W : Type*} [Fintype W] (p Y : W → ℝ)
    (hp : IsPmf p) (hmean : ∑ w, p w * Y w = 0) (L : ℕ) (hL : 2 ≤ L)
    (hbound : ∀ w, |Y w| ≤ 2 * bernB1)
    (hvar : ∑ w, p w * (Y w) ^ 2 ≤ bernV9 / (L : ℝ))
    (n : ℕ) :
    eventProb p n (fun r => (n : ℝ) / (2 * (L : ℝ)) ≤ |∑ i, Y (r i)|)
      ≤ 2 * Real.exp (-((n : ℝ) / (bernCB * (L : ℝ)))) := by
  classical
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hM : (0 : ℝ) < 2 * bernB1 := mul_pos (by norm_num) bernB1_pos
  have hε : (0 : ℝ) < 1 / (2 * (L : ℝ)) := by positivity
  have h2 := bernstein_two_sided p Y hp hmean (2 * bernB1) (bernV9 / (L : ℝ))
    hM hbound hvar n (1 / (2 * (L : ℝ))) hε
  have eS : (n : ℝ) * (1 / (2 * (L : ℝ))) = (n : ℝ) / (2 * (L : ℝ)) := by ring
  rw [eS] at h2
  have e : (-(n : ℝ) * (1 / (2 * (L : ℝ))) ^ 2
      / (2 * (bernV9 / (L : ℝ)) + 2 * (2 * bernB1) * (1 / (2 * (L : ℝ))) / 3))
      = (-((n : ℝ) / (bernCB * (L : ℝ)))) := by
    have hCB : bernCB = 8 * bernV9 + (8 / 3) * bernB1 := rfl
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLr
    have h2L : (2 : ℝ) * (L : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hCBL : bernCB * (L : ℝ) ≠ 0 :=
      ne_of_gt (mul_pos bernCB_pos hLr)
    have hV9L : (0 : ℝ) < bernV9 / (L : ℝ) := div_pos bernV9_pos hLr
    have hDpos : (0 : ℝ) < 2 * (bernV9 / (L : ℝ))
        + 2 * (2 * bernB1) * (1 / (2 * (L : ℝ))) / 3 := by
      have t2 : (0 : ℝ) ≤ 2 * (2 * bernB1) * (1 / (2 * (L : ℝ))) / 3 := by
        apply div_nonneg _ (by norm_num)
        apply mul_nonneg _ (div_nonneg (by norm_num) (by linarith))
        linarith [bernB1_pos]
      linarith [hV9L]
    have hDne : 2 * (bernV9 / (L : ℝ))
        + 2 * (2 * bernB1) * (1 / (2 * (L : ℝ))) / 3 ≠ 0 := ne_of_gt hDpos
    rw [hCB]
    field_simp
    ring
  rw [e] at h2
  exact h2
