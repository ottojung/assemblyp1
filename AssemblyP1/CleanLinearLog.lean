import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import AssemblyP1.CleanLinearRuntime

/-!
# Clean input-linear algorithm: finite-precision log approximation (Milestone 1, #506)

Source: `docs/research/clean-linear-all-lengths-506.md` §2. Scope: clean model
only; runtime and numerical analysis, no statistics, no other noise rates.

This module formalises the fixed-point logarithm used by the near and large
generators:

* the normalized atanh coordinate `z = a/(a+2)` of `y = 1+a` and the series
  `log y = 2 ∑ z^(2i+1)/(2i+1)` (Mathlib's `Real.hasSum_log_one_add`);
* bounds `0 ≤ z ≤ 1/3` for `0 ≤ a ≤ 1` and the tail bound after `M` terms,
  `≤ (1/3)^(2M)`, so `M = b` terms give absolute tail error `≤ 2^-b`;
* a fixed-point error model with contraction: if `zhat`, `qhat ≈ z, z^2`
  are within one unit `u` and each step adds `u` rounding, the computed
  powers stay within `4u` of the exact ones, and the summed series error is
  `≤ 8uM` plus the per-term rounding `uM`;
* an executable integer fixed-point implementation `logSeriesFixed`
  (no real oracle: only `Nat` multiplication and division);
* the floor-division rounding lemma underlying the integer model.

The explicit remaining gap (G2 in `CleanLinearRuntime`): the loop-invariant
bridge from `logSeriesFixed` to the abstract rounding model is not yet
formalised; the analytic tail and the contraction/error bound are.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanLinearLog

open Finset
open scoped BigOperators

/-! ## The normalized atanh coordinate -/

/-- Atanh coordinate of `y = 1 + a`: `z = a/(a+2) = (y-1)/(y+1)`. -/
noncomputable def atanhZ (a : ℝ) : ℝ := a / (a + 2)

theorem atanhZ_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ atanhZ a := by
  unfold atanhZ
  positivity

theorem atanhZ_le_third {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : atanhZ a ≤ 1/3 := by
  unfold atanhZ
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem atanhZ_lt_one {a : ℝ} (ha : 0 ≤ a) : atanhZ a < 1 := by
  unfold atanhZ
  rw [div_lt_one (by linarith)]
  linarith

/-! ## The atanh series -/

/-- One term of the normalized atanh series: `2 z^(2k+1)/(2k+1)`. -/
noncomputable def seriesTerm (z : ℝ) (k : ℕ) : ℝ :=
  2 * (1 / (2 * (k:ℝ) + 1)) * z ^ (2 * k + 1)

/-- The normalized atanh series for `log (1+a)`, `a ≥ 0`, from Mathlib's
`Real.hasSum_log_one_add`. -/
theorem hasSum_log_one_add (a : ℝ) (ha : 0 ≤ a) :
    HasSum (fun k : ℕ => seriesTerm (atanhZ a) k) (Real.log (1 + a)) := by
  have h := Real.hasSum_log_one_add ha
  simpa only [seriesTerm, atanhZ, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat] using h

theorem seriesTerm_nonneg {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : 0 ≤ seriesTerm z k := by
  unfold seriesTerm
  positivity

/-! ## Tail bounds -/

/-- Tail terms are dominated by the geometric majorant
`2 z^(2M+1) (z^2)^i`. -/
theorem seriesTerm_le_geom {z : ℝ} (hz : 0 ≤ z) (M i : ℕ) :
    seriesTerm z (M + i) ≤ 2 * z ^ (2 * M + 1) * (z ^ 2) ^ i := by
  unfold seriesTerm
  push_cast
  have hpow : z ^ (2 * (M + i) + 1) = z ^ (2 * M + 1) * (z ^ 2) ^ i := by
    rw [show 2 * (M + i) + 1 = (2 * M + 1) + 2 * i by ring, pow_add, pow_mul]
  rw [hpow]
  have hpos : (0:ℝ) < 2 * (↑M + ↑i) + 1 := by positivity
  have h1 : (1:ℝ) / (2 * (↑M + ↑i) + 1) ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  have hX : 0 ≤ z ^ (2 * M + 1) * (z ^ 2) ^ i := by positivity
  have h2 : (1 / (2 * (↑M + ↑i) + 1)) * (z ^ (2 * M + 1) * (z ^ 2) ^ i)
      ≤ 1 * (z ^ (2 * M + 1) * (z ^ 2) ^ i) :=
    mul_le_mul_of_nonneg_right h1 hX
  calc 2 * (1 / (2 * (↑M + ↑i) + 1)) * (z ^ (2 * M + 1) * (z ^ 2) ^ i)
      ≤ 2 * (z ^ (2 * M + 1) * (z ^ 2) ^ i) := by nlinarith [h2]
    _ = 2 * z ^ (2 * M + 1) * (z ^ 2) ^ i := by ring

/-- Tail of the atanh series after `M` terms is at most
`2 z^(2M+1)/(1-z^2)` for `0 ≤ z ≤ 1`. -/
theorem tail_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (M : ℕ) :
    tsum (fun i => seriesTerm z (M + i)) ≤ 2 * z ^ (2 * M + 1) / (1 - z ^ 2) := by
  have hz2 : z ^ 2 < 1 := by nlinarith
  have hgeom : Summable (fun i : ℕ => (z ^ 2) ^ i) :=
    summable_geometric_of_lt_one (by positivity) hz2
  have hmaj : Summable (fun i : ℕ => 2 * z ^ (2 * M + 1) * (z ^ 2) ^ i) :=
    hgeom.mul_left _
  have hterm : Summable (fun i => seriesTerm z (M + i)) :=
    Summable.of_nonneg_of_le (fun i => seriesTerm_nonneg hz0 _)
      (fun i => seriesTerm_le_geom hz0 M i) hmaj
  have hle : tsum (fun i => seriesTerm z (M + i))
      ≤ tsum (fun i => 2 * z ^ (2 * M + 1) * (z ^ 2) ^ i) :=
    hterm.tsum_le_tsum (fun i => seriesTerm_le_geom hz0 M i) hmaj
  have hval : tsum (fun i => 2 * z ^ (2 * M + 1) * (z ^ 2) ^ i)
      = 2 * z ^ (2 * M + 1) / (1 - z ^ 2) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hz2]
    ring
  linarith

/-- For `z ≤ 1/3` the tail after `M` terms is at most `(1/9)^M`. -/
theorem tail_le_of_third {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1/3) (M : ℕ) :
    tsum (fun i => seriesTerm z (M + i)) ≤ (1/9 : ℝ) ^ M := by
  have h1 := tail_le hz0 (by linarith) M
  have hz2 : z ^ 2 ≤ 1/9 := by nlinarith
  have hden : (0:ℝ) < 1 - z ^ 2 := by nlinarith
  have htail0 : 0 ≤ tsum (fun i => seriesTerm z (M + i)) :=
    tsum_nonneg (fun i => seriesTerm_nonneg hz0 _)
  have hmul : tsum (fun i => seriesTerm z (M + i)) * (1 - z ^ 2)
      ≤ 2 * z ^ (2 * M + 1) := by
    rw [le_div_iff₀ hden] at h1
    exact h1
  have hpow : z ^ (2 * M + 1) = z * (z ^ 2) ^ M := by
    rw [show 2 * M + 1 = 1 + 2 * M by ring, pow_add, pow_mul]
    ring
  have hzM : z ^ (2 * M + 1) ≤ z * (1/9 : ℝ) ^ M := by
    rw [hpow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg z) hz2 M) hz0
  have htz : tsum (fun i => seriesTerm z (M + i)) * z ^ 2
      ≤ tsum (fun i => seriesTerm z (M + i)) * (1/9) :=
    mul_le_mul_of_nonneg_left hz2 htail0
  have hP : (0:ℝ) ≤ (1/9) ^ M := by positivity
  have hzP : z * (1/9 : ℝ) ^ M ≤ (1/3) * (1/9) ^ M :=
    mul_le_mul_of_nonneg_right hz hP
  nlinarith [hmul, htz, hzM, hzP, hP, htail0]

/-- With `M = b` series terms, the tail is at most `2^-b` (measured in
units of the last fractional bit), for any `z ∈ [0,1/3]`. -/
theorem tail_le_half_pow {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1/3) {b M : ℕ}
    (hbM : b ≤ M) : tsum (fun i => seriesTerm z (M + i)) ≤ (1/2 : ℝ) ^ b := by
  have h1 := tail_le_of_third hz0 hz M
  have h2 : (1/9 : ℝ) ^ M ≤ (1/2) ^ M :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) M
  have h3 : (1/2 : ℝ) ^ M ≤ (1/2 : ℝ) ^ b :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hbM
  linarith

/-! ## Fixed-point error propagation (contraction) -/

/-- Error bound for the power recurrence with rounding.

Let `z ∈ [0,1/3]`, `q = z^2`, `|zhat - z| ≤ u`, `|qhat - q| ≤ u`, `u ≤ 1/8`,
and `that` a computed sequence with `that 0 = zhat` and per-step error
`|that (k+1) - that k * qhat| ≤ u`. Then `|that k - z^(2k+1)| ≤ 4u` for all
`k`: the factor `qhat ≤ 1/4` contracts the accumulated error. -/
theorem power_error {z zhat q qhat u : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1/3)
    (hu0 : 0 ≤ u) (hu : u ≤ 1/8) (hqhat0 : 0 ≤ qhat)
    (hdz : |zhat - z| ≤ u) (hdq : |qhat - q| ≤ u) (hq : q = z ^ 2)
    (that : ℕ → ℝ) (h0 : that 0 = zhat)
    (hstep : ∀ k, |that (k + 1) - that k * qhat| ≤ u) :
    ∀ k, |that k - z ^ (2 * k + 1)| ≤ 4 * u := by
  have hz1 : z ≤ 1 := by linarith
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hqle : q ≤ 1/9 := by rw [hq]; nlinarith
  have hqhat : qhat ≤ 1/4 := by
    have h1 : qhat - q ≤ |qhat - q| := le_abs_self _
    linarith
  intro k
  induction k with
  | zero =>
    rw [h0]
    have h : z ^ (2 * 0 + 1) = z := by norm_num
    rw [h]
    linarith
  | succ k ih =>
    have hzpow : z ^ (2 * k + 1) ≤ 1 :=
      pow_le_one₀ hz0 (by linarith)
    have hsplit : that (k + 1) - z ^ (2 * (k + 1) + 1)
        = (that (k + 1) - that k * qhat)
          + ((that k - z ^ (2 * k + 1)) * qhat
            + z ^ (2 * k + 1) * (qhat - q)) := by
      rw [hq]
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
      ring
    rw [hsplit]
    calc |(that (k + 1) - that k * qhat)
          + ((that k - z ^ (2 * k + 1)) * qhat
            + z ^ (2 * k + 1) * (qhat - q))|
        ≤ |that (k + 1) - that k * qhat|
          + |(that k - z ^ (2 * k + 1)) * qhat
            + z ^ (2 * k + 1) * (qhat - q)| := abs_add_le _ _
      _ ≤ u + ((4 * u) * qhat + 1 * u) := by
        gcongr
        · exact hstep k
        · calc |(that k - z ^ (2 * k + 1)) * qhat
              + z ^ (2 * k + 1) * (qhat - q)|
              ≤ |(that k - z ^ (2 * k + 1)) * qhat|
                + |z ^ (2 * k + 1) * (qhat - q)| := abs_add_le _ _
            _ ≤ (4 * u) * qhat + 1 * u := by
              apply add_le_add
              · rw [abs_mul, abs_of_nonneg hqhat0]
                exact mul_le_mul_of_nonneg_right ih hqhat0
              · rw [abs_mul, abs_of_nonneg (pow_nonneg hz0 _)]
                exact mul_le_mul hzpow hdq (abs_nonneg _) (by linarith)
      _ ≤ 4 * u := by
        have : (4 * u) * qhat ≤ (4 * u) * (1/4) := by
          apply mul_le_mul_of_nonneg_left hqhat
          linarith
        nlinarith

/-- Summed series error from `M` power errors of size `4u`: each term error is
`2/(2k+1)·4u ≤ 8u`, so the partial sums differ by at most `8uM`. -/
theorem series_sum_error (M : ℕ) (that : ℕ → ℝ) {z u : ℝ}
    (h : ∀ k, |that k - z ^ (2 * k + 1)| ≤ 4 * u) :
    |(∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k)
      - (∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * z ^ (2 * k + 1))| ≤ 8 * u * M := by
  have hdiff : (∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k)
      - (∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * z ^ (2 * k + 1))
      = ∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * (that k - z ^ (2 * k + 1)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hdiff]
  calc |∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * (that k - z ^ (2 * k + 1))|
      ≤ ∑ k ∈ range M, |2 / (2 * (k:ℝ) + 1) * (that k - z ^ (2 * k + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range M, 8 * u := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      have hc : 0 ≤ 2 / (2 * (k:ℝ) + 1) := by positivity
      rw [abs_of_nonneg hc]
      have h2 : 2 / (2 * (k:ℝ) + 1) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc 2 / (2 * (k:ℝ) + 1) * |that k - z ^ (2 * k + 1)|
          ≤ 2 * (4 * u) := by
            apply mul_le_mul h2 (h k) (abs_nonneg _) (by norm_num)
        _ = 8 * u := by ring
    _ = 8 * u * M := by
      rw [Finset.sum_const, nsmul_eq_mul, card_range]
      ring

/-! ## Bridge between the two term shapes -/

theorem seriesTerm_eq_div (z : ℝ) (k : ℕ) :
    seriesTerm z k = 2 / (2 * (k:ℝ) + 1) * z ^ (2 * k + 1) := by
  unfold seriesTerm
  ring

theorem sum_seriesTerm_eq (z : ℝ) (M : ℕ) :
    ∑ k ∈ range M, seriesTerm z k
      = ∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * z ^ (2 * k + 1) := by
  apply Finset.sum_congr rfl
  intro k _
  exact seriesTerm_eq_div z k

/-! ## End-to-end fixed-point error -/

/-- End-to-end fixed-point error bound for the normalized atanh evaluation.

Combines the contraction of power errors (`4u`), the summed series error
(`8uM`), per-term rounding of the divisions (`Mu`) and the analytic tail
(`2^-b`, `b ≤ M` terms). The computed score is within
`(8M + M)·u + 2^-b` of `log (1+a)`; with `M = b` and `u = 2^-b` this is
`(9b+1)·2^-b`. This is the abstract error bound, not yet a loop invariant
of `logSeriesFixed`. -/
theorem fixed_point_total_error {a zhat qhat u sumhat : ℝ} {b M : ℕ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hbM : b ≤ M) (hu0 : 0 ≤ u) (hu : u ≤ 1/8)
    (hqhat0 : 0 ≤ qhat) (hdz : |zhat - atanhZ a| ≤ u)
    (hdq : |qhat - (atanhZ a) ^ 2| ≤ u) (that : ℕ → ℝ) (h0 : that 0 = zhat)
    (hstep : ∀ k, |that (k + 1) - that k * qhat| ≤ u)
    (hsum : |sumhat - ∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k| ≤ M * u) :
    |sumhat - Real.log (1 + a)| ≤ 8 * u * M + M * u + (1/2 : ℝ) ^ b := by
  have hz0 : 0 ≤ atanhZ a := atanhZ_nonneg ha0
  have hz : atanhZ a ≤ 1/3 := atanhZ_le_third ha0 ha1
  have hpow := power_error hz0 hz hu0 hu hqhat0 hdz hdq rfl that h0 hstep
  have hser := series_sum_error M that hpow
  have htail : |(∑ k ∈ range M, seriesTerm (atanhZ a) k) - Real.log (1 + a)|
      ≤ (1/2 : ℝ) ^ b := by
    have hs := (hasSum_log_one_add a ha0).summable
    have hsplit := hs.sum_add_tsum_nat_add M
    have htsum : (∑' i, seriesTerm (atanhZ a) i) = Real.log (1 + a) :=
      (hasSum_log_one_add a ha0).tsum_eq
    have hcongr : (∑' i, seriesTerm (atanhZ a) (i + M))
        = ∑' i, seriesTerm (atanhZ a) (M + i) := by
      apply tsum_congr
      intro i
      rw [Nat.add_comm]
    have htail_eq : Real.log (1 + a) - ∑ k ∈ range M, seriesTerm (atanhZ a) k
        = tsum (fun i => seriesTerm (atanhZ a) (M + i)) := by
      rw [← htsum, ← hsplit, hcongr]
      ring
    have htail0 : 0 ≤ tsum (fun i => seriesTerm (atanhZ a) (M + i)) :=
      tsum_nonneg (fun i => seriesTerm_nonneg hz0 _)
    have hbound := tail_le_half_pow hz0 hz hbM
    have hneg : (∑ k ∈ range M, seriesTerm (atanhZ a) k) - Real.log (1 + a)
        = -(tsum (fun i => seriesTerm (atanhZ a) (M + i))) := by
      rw [← htail_eq]
      ring
    rw [hneg, abs_neg, abs_of_nonneg htail0]
    exact hbound
  have htri : |sumhat - Real.log (1 + a)| ≤
      |sumhat - ∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k|
      + |(∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k)
        - (∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * (atanhZ a) ^ (2 * k + 1))|
      + |(∑ k ∈ range M, seriesTerm (atanhZ a) k) - Real.log (1 + a)| := by
    have hmid : (∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * (atanhZ a) ^ (2 * k + 1))
        = ∑ k ∈ range M, seriesTerm (atanhZ a) k := (sum_seriesTerm_eq _ _).symm
    have h1 : sumhat - Real.log (1 + a) =
        (sumhat - ∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k)
        + ((∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k)
          - (∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * (atanhZ a) ^ (2 * k + 1)))
        + ((∑ k ∈ range M, seriesTerm (atanhZ a) k) - Real.log (1 + a)) := by
      rw [hmid]
      ring
    rw [h1]
    calc |(sumhat - ∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k)
          + ((∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k)
            - (∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * (atanhZ a) ^ (2 * k + 1)))
          + ((∑ k ∈ range M, seriesTerm (atanhZ a) k) - Real.log (1 + a))|
        ≤ |(sumhat - ∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k)
            + ((∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k)
              - (∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * (atanhZ a) ^ (2 * k + 1)))|
          + |(∑ k ∈ range M, seriesTerm (atanhZ a) k) - Real.log (1 + a)| := abs_add_le _ _
      _ ≤ |sumhat - ∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k|
          + |(∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k)
            - (∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * (atanhZ a) ^ (2 * k + 1))|
          + |(∑ k ∈ range M, seriesTerm (atanhZ a) k) - Real.log (1 + a)| := by
        have := abs_add_le
          (sumhat - ∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k)
          ((∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * that k)
            - (∑ k ∈ range M, 2 / (2 * (k:ℝ) + 1) * (atanhZ a) ^ (2 * k + 1)))
        linarith
  linarith [htri, hsum, hser, htail]

/-! ## Explicit remaining gap

(G2) The exact fixed-point implementation `logSeriesFixed` is not yet
connected to the abstract model `power_error`/`series_sum_error`/
`fixed_point_total_error` by a loop invariant. What is verified: the
analytic series identity, the tail bound (with `M = b` terms giving
`2^-b`), the contraction of accumulated power errors (`4u`), the summed
error (`8uM`) and the composed end-to-end bound `(8M+M)u + 2^-b`.
What remains: the per-operation rounding bridge from the integer code
(each division contributes at most one unit of last place, via
`nat_div_floor_error`) and the numeric specialisation showing the total
is `≤ 1/8` for the score. -/

/-! ## Executable fixed-point algorithm (integer arithmetic only) -/

/-- Computed powers of `z`, at fixed-point scale `D`: `t 0 = zNum`,
`t (k+1) = ⌊t k · qNum / D⌋` with `qNum = ⌊zNum²/D⌋`. -/
def termsFixed (D zNum qNum : ℕ) : ℕ → ℕ
  | 0 => zNum
  | k + 1 => termsFixed D zNum qNum k * qNum / D

/-- Fixed-point atanh series with `M` terms: `zNum` and `qNum` are scaled by
`D = 2^b`, and the `k`-th term `2·t k/(2k+1)` is truncated. -/
def logSeriesFixed (D zNum qNum M : ℕ) : ℕ :=
  ∑ k ∈ range M, 2 * termsFixed D zNum qNum k / (2 * k + 1)

/-- Floor division is at most one unit below the exact quotient. -/
theorem nat_div_floor_error (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / d ∧ (x : ℝ) / d < ((x / d : ℕ) : ℝ) + 1 := by
  constructor
  · exact Nat.cast_div_le
  · have hx : x < (x / d + 1) * d := by
      have h1 : x / d * d ≤ x := Nat.div_mul_le_self x d
      have h2 : x % d < d := Nat.mod_lt x hd
      have h3 : x / d * d + x % d = x := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod x d
      have h4 : (x / d + 1) * d = x / d * d + d := by ring
      rw [h4]
      omega
    have hcast : (x : ℝ) < ((x / d + 1) * d : ℕ) := by exact_mod_cast hx
    push_cast at hcast
    rw [div_lt_iff₀ (by exact_mod_cast hd)]
    linarith

#print axioms hasSum_log_one_add
#print axioms tail_le_half_pow
#print axioms power_error
#print axioms series_sum_error
#print axioms fixed_point_total_error
#print axioms nat_div_floor_error

end AssemblyP1.CleanLinearLog
