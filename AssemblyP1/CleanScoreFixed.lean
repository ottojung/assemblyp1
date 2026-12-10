import AssemblyP1.CleanLinearLog

/-!
# Approximate log score: integer fixed-point arithmetic (Milestone 1, #506)

Source: `docs/research/clean-linear-all-lengths-506.md` §3 (frequency filter and
score). Clean model only.

The note scores a candidate with aggregate third-block frequencies
`N3(e)`, candidate edge counts `a_e`, candidate length `h`, and the penalty
`-(h-L)·log 64`:
`Σ_e N3(e)·log a_e - n3·log h - 6(h-L)·log 2`.
This module formalises the **bounded-arithmetic bridge**:

* `LogTable D ℓ H ε`: an integer table `ℓ` at scale `D = 2^b` whose scaled
  entries are within `ε` of `log j` on `[1, H]`;
* `mathScore` (real score) and `approxScore` (integer score, only bounded-word
  multiplications and additions);
* `approxScore_error`: for **positive candidates** (`a_e ≥ 1`, `h ≥ 1`) the
  scaled integer score is within `ε·(2·n3 + 6·(h-L))` of the mathematical
  score;
* `approxScore_error_le_eighth`: if `ε = 2^-b` and `2^b ≥ 64(n+L)` (true for
  the note's `b = 40⌈log₂(nL+L+2)⌉`), the uniform error is at most `1/8`.

The bridge takes the table error `ε` as input. Feeding it from the atanh
series is `CleanLinearLog.tail_le_half_pow` (tail `≤ 2^-b` for `M = b`
terms); the loop-invariant link from the executable `logSeriesFixed` to that
exact-real model remains the explicit gap G2 documented there.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanScoreFixed

open Finset
open AssemblyP1.CleanLinearLog

/-- A fixed-point log table `ℓ` at scale `D` with absolute error `ε` on
`[1, H]`. -/
def LogTable (D : ℕ) (ℓ : ℕ → ℤ) (H : ℕ) (ε : ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ H → |((ℓ j : ℤ) : ℝ) / D - Real.log j| ≤ ε

/-- Mathematical third-block score of a candidate (note §3), with the penalty
`-(h-L)·log 64 = -6(h-L)·log 2`. -/
noncomputable def mathScore {ι : Type} (E : Finset ι) (N3 a : ι → ℕ)
    (n3 h L : ℕ) : ℝ :=
  (∑ e ∈ E, N3 e * Real.log (a e)) - n3 * Real.log h
    - 6 * ((h:ℝ) - L) * Real.log 2

/-- Integer fixed-point score: the executable bounded-word computation.
Every operation is a bounded-word multiplication, addition or subtraction of
the table values; no real logarithm is evaluated. -/
def approxScore {ι : Type} (E : Finset ι) (N3 a : ι → ℕ) (ℓ : ℕ → ℤ)
    (n3 h L : ℕ) : ℤ :=
  (∑ e ∈ E, N3 e * ℓ (a e)) - n3 * ℓ h - 6 * (h - L) * ℓ 2

/-- Triangle inequality for a difference of differences. -/
theorem abs_sub_sub_sub_le (x y z : ℝ) : |x - y - z| ≤ |x| + |y| + |z| := by
  have h1 : |x - y - z| ≤ |x - y| + |z| := by
    have h := abs_add_le (x - y) (-z)
    rw [abs_neg] at h
    simpa [sub_eq_add_neg] using h
  have h2 : |x - y| ≤ |x| + |y| := by
    have h := abs_add_le x (-y)
    rw [abs_neg] at h
    simpa [sub_eq_add_neg] using h
  linarith

/-- **Uniform score error.** For positive candidates (`a_e ≥ 1`, `h ≥ 1`,
`2 ≤ H`), the scaled integer score differs from the mathematical score by at
most `ε·(2·n3 + 6·(h-L))`, where `ε` is the table error. -/
theorem approxScore_error {ι : Type} [DecidableEq ι]
    (D H : ℕ) (ℓ : ℕ → ℤ) (ε : ℝ) (hε : LogTable D ℓ H ε)
    (E : Finset ι) (N3 a : ι → ℕ) (n3 h L : ℕ)
    (hN3sum : ∑ e ∈ E, N3 e = n3)
    (ha : ∀ e ∈ E, 1 ≤ a e) (hacap : ∀ e ∈ E, a e ≤ H)
    (hh : 1 ≤ h) (hH : h ≤ H) (h2H : 2 ≤ H) (hL : L ≤ h) :
    |((approxScore E N3 a ℓ n3 h L : ℤ) : ℝ) / D - mathScore E N3 a n3 h L|
      ≤ ε * (2 * n3 + 6 * ((h:ℝ) - L)) := by
  have hcast : ((approxScore E N3 a ℓ n3 h L : ℤ) : ℝ) / D
      = (∑ e ∈ E, N3 e * (((ℓ (a e) : ℤ) : ℝ) / D))
        - n3 * (((ℓ h : ℤ) : ℝ) / D)
        - 6 * (h - L) * (((ℓ 2 : ℤ) : ℝ) / D) := by
    unfold approxScore
    push_cast
    rw [sub_div, sub_div, Finset.sum_div]
    have hcongr : ∀ x ∈ E,
        (↑(N3 x) * ↑(ℓ (a x)) : ℝ) / ↑D = (↑D)⁻¹ * ↑(N3 x) * ↑(ℓ (a x)) := by
      intro x _
      rw [div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl hcongr]
    ring_nf
  rw [hcast, mathScore]
  have hterm : ∀ e ∈ E,
      |N3 e * (((ℓ (a e) : ℤ) : ℝ) / D) - N3 e * Real.log (a e)| ≤ N3 e * ε := by
    intro e he
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (N3 e : ℝ))]
    exact mul_le_mul_of_nonneg_left (hε (a e) (ha e he) (hacap e he)) (by positivity)
  have hsum : |(∑ e ∈ E, N3 e * (((ℓ (a e) : ℤ) : ℝ) / D))
        - ∑ e ∈ E, N3 e * Real.log (a e)| ≤ (∑ e ∈ E, N3 e) * ε := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ e ∈ E, (N3 e * (((ℓ (a e) : ℤ) : ℝ) / D) - N3 e * Real.log (a e))|
        ≤ ∑ e ∈ E,
            |N3 e * (((ℓ (a e) : ℤ) : ℝ) / D) - N3 e * Real.log (a e)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ E, N3 e * ε := Finset.sum_le_sum hterm
      _ = (∑ e ∈ E, N3 e) * ε := by
        push_cast
        rw [Finset.sum_mul]
  have hheight : |n3 * (((ℓ h : ℤ) : ℝ) / D) - n3 * Real.log h| ≤ n3 * ε := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n3 : ℝ))]
    exact mul_le_mul_of_nonneg_left (hε h hh hH) (by positivity)
  have hnonneg : (0:ℝ) ≤ (h:ℝ) - L := by
    have : (L:ℝ) ≤ h := by exact_mod_cast hL
    linarith
  have htwo : |6 * ((h:ℝ) - L) * (((ℓ 2 : ℤ) : ℝ) / D) - 6 * ((h:ℝ) - L) * Real.log 2|
      ≤ 6 * ((h:ℝ) - L) * ε := by
    rw [← mul_sub, abs_mul,
      abs_of_nonneg (by nlinarith : (0:ℝ) ≤ 6 * ((h:ℝ) - L))]
    exact mul_le_mul_of_nonneg_left (hε 2 (by omega) h2H) (by nlinarith)
  have htri : |(∑ e ∈ E, N3 e * (((ℓ (a e) : ℤ) : ℝ) / D))
        - n3 * (((ℓ h : ℤ) : ℝ) / D)
        - 6 * (h - L) * (((ℓ 2 : ℤ) : ℝ) / D)
        - ((∑ e ∈ E, N3 e * Real.log (a e)) - n3 * Real.log h
          - 6 * ((h:ℝ) - L) * Real.log 2)|
      ≤ |(∑ e ∈ E, N3 e * (((ℓ (a e) : ℤ) : ℝ) / D))
            - ∑ e ∈ E, N3 e * Real.log (a e)|
        + |n3 * (((ℓ h : ℤ) : ℝ) / D) - n3 * Real.log h|
        + |6 * (h - L) * (((ℓ 2 : ℤ) : ℝ) / D) - 6 * ((h:ℝ) - L) * Real.log 2| := by
    have heq : (∑ e ∈ E, N3 e * (((ℓ (a e) : ℤ) : ℝ) / D))
          - n3 * (((ℓ h : ℤ) : ℝ) / D)
          - 6 * (h - L) * (((ℓ 2 : ℤ) : ℝ) / D)
          - ((∑ e ∈ E, N3 e * Real.log (a e)) - n3 * Real.log h
            - 6 * ((h:ℝ) - L) * Real.log 2)
        = ((∑ e ∈ E, N3 e * (((ℓ (a e) : ℤ) : ℝ) / D))
            - ∑ e ∈ E, N3 e * Real.log (a e))
          - (n3 * (((ℓ h : ℤ) : ℝ) / D) - n3 * Real.log h)
          - (6 * (h - L) * (((ℓ 2 : ℤ) : ℝ) / D) - 6 * ((h:ℝ) - L) * Real.log 2) := by
      ring
    rw [heq]
    exact abs_sub_sub_sub_le _ _ _

  calc |(∑ e ∈ E, N3 e * (((ℓ (a e) : ℤ) : ℝ) / D))
        - n3 * (((ℓ h : ℤ) : ℝ) / D)
        - 6 * (h - L) * (((ℓ 2 : ℤ) : ℝ) / D)
        - ((∑ e ∈ E, N3 e * Real.log (a e)) - n3 * Real.log h
          - 6 * (h - L) * Real.log 2)|
      ≤ _ := htri
    _ ≤ (∑ e ∈ E, N3 e) * ε + n3 * ε + 6 * (h - L) * ε := by linarith
    _ = ε * (2 * n3 + 6 * ((h:ℝ) - L)) := by rw [hN3sum]; ring_nf

/-- **Uniform `1/8` error.** If the table error is `2^-b` and
`2^b ≥ 64(n+L)`, then every positive candidate with `n3 ≤ n` and `h ≤ n+L`
has score error at most `1/8`. The note's `b = 40⌈log₂(nL+L+2)⌉` satisfies
the power hypothesis with room to spare. -/
theorem approxScore_error_le_eighth {ι : Type} [DecidableEq ι]
    (D H n b : ℕ) (ℓ : ℕ → ℤ) (hε : LogTable D ℓ H ((1/2 : ℝ) ^ b))
    (E : Finset ι) (N3 a : ι → ℕ) (n3 h Lc : ℕ)
    (hN3sum : ∑ e ∈ E, N3 e = n3)
    (ha : ∀ e ∈ E, 1 ≤ a e) (hacap : ∀ e ∈ E, a e ≤ H)
    (hh : 1 ≤ h) (hH : h ≤ H) (h2H : 2 ≤ H)
    (hn3 : n3 ≤ n) (hhcap : h ≤ n + Lc) (hLc : Lc ≤ h)
    (hpow : 64 * (n + Lc) ≤ 2 ^ b) :
    |((approxScore E N3 a ℓ n3 h Lc : ℤ) : ℝ) / D
        - mathScore E N3 a n3 h Lc| ≤ 1/8 := by
  have herr := approxScore_error D H ℓ ((1/2 : ℝ) ^ b) hε E N3 a n3 h Lc
    hN3sum ha hacap hh hH h2H hLc
  have hpowR : (0:ℝ) < (2:ℝ) ^ b := by positivity
  have h64 : (64:ℝ) * (n + Lc) ≤ (2:ℝ) ^ b := by exact_mod_cast hpow
  have hbound : (8:ℝ) * (n + Lc) * (1/2 : ℝ) ^ b ≤ 1/8 := by
    have hhalf : (1/2 : ℝ) ^ b = 1 / (2:ℝ) ^ b := by
      have h2 : (1/2 : ℝ) = 2⁻¹ := by norm_num
      rw [h2, inv_pow, one_div]
    rw [hhalf, mul_one_div, div_le_iff₀ hpowR]
    nlinarith
  have hcoef : ((1/2 : ℝ) ^ b) * (2 * n3 + 6 * ((h:ℝ) - Lc)) ≤ (1/2 : ℝ) ^ b
      * (8 * (n + Lc)) := by
    have hXY : (2 * n3 + 6 * ((h:ℝ) - Lc)) ≤ 8 * (n + Lc) := by
      have h1 : (n3 : ℝ) ≤ n := by exact_mod_cast hn3
      have h2 : (h : ℝ) ≤ n + Lc := by exact_mod_cast hhcap
      have h3 : (0:ℝ) ≤ Lc := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_left hXY (by positivity)
  have : ((1/2 : ℝ) ^ b) * (8 * (n + Lc)) ≤ 1/8 := by
    rw [mul_comm]
    exact hbound
  linarith

/-! ## Executability -/

/-- The integer series actually computes: with scale `4`, `zNum = 1`,
`qNum = 0` and three terms, the only nonzero contribution is
`2·1/1 = 2`. -/
example : logSeriesFixed 4 1 0 3 = 2 := by decide

/-! ## Remaining gap

The table error hypothesis `LogTable D ℓ H ε` is discharged by the atanh
series tail (`CleanLinearLog.tail_le_half_pow`, `M = b` terms) once the
executable `logSeriesFixed` is connected to the exact-real partial sums
(gap G2 in `CleanLinearRuntime`). This module closes the other half: from a
table error `2^-b` to the uniform `1/8` score error via bounded-word
arithmetic only. -/

#print axioms approxScore_error
#print axioms approxScore_error_le_eighth

end AssemblyP1.CleanScoreFixed
