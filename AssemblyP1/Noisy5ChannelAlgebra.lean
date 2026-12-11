import AssemblyP1.NoisyReadModel
import Mathlib.Tactic

/-! Exact 5% symmetric substitution channel algebra over the rationals
(milestone 3 of #506, algorithm-independent part).

The real-valued model is `AssemblyP1.NoisyReadModel.baseChannel` at
`ε = 1/20`. This file fixes the rational specializations

* `K5 a b = 19/20` if `a = b`, else `1/60` (the 5% channel), and
* `M5 a b = 59/56` if `a = b`, else `-1/56` (its inverse),

and proves `K5 * M5 = M5 * K5 = I` entrywise, the unbiasedness of the
debiased indicator `M5 a ·` for one read position, and the per-symbol
second moments `V = 3307/3136` (matching clean letter) and
`U = 59/3136` (differing clean letter) used by the debiased count
estimators in `docs/research/dense-split-certificate-506.md` §2 and
`docs/research/sparse-dense-audit-506.md` §1. It closes with the
read-level product forms of the same identities.

No 5% algorithm, upper bound, or estimator correctness claim is made
here; those wait for milestone 2 of #506. -/
namespace AssemblyP1.Noisy5ChannelAlgebra

open ResearchQuestions NoisyReadModel
open scoped BigOperators Classical

/-- The exact 5% substitution channel over `ℚ`: `19/20` on the diagonal,
`1/60` off it. Its cast to `ℝ` is `baseChannel (1/20)`. -/
def K5 (a b : DNA) : ℚ := if a = b then 19 / 20 else 1 / 60

/-- The inverse channel over `ℚ`: `59/56` on the diagonal, `-1/56` off it.
Used as the debiasing score: for a prescribed letter `a` and observed
letter `y`, `M5 a y` is the unbiased indicator score. -/
def M5 (a b : DNA) : ℚ := if a = b then 59 / 56 else -1 / 56

theorem K5_self (a : DNA) : K5 a a = 19 / 20 := by simp [K5]

theorem K5_ne {a b : DNA} (h : a ≠ b) : K5 a b = 1 / 60 := by simp [K5, h]

theorem M5_self (a : DNA) : M5 a a = 59 / 56 := by simp [M5]

theorem M5_ne {a b : DNA} (h : a ≠ b) : M5 a b = -1 / 56 := by simp [M5, h]

theorem M5_symm (a b : DNA) : M5 a b = M5 b a := by
  by_cases h : a = b
  · subst h; rfl
  · simp [M5, h, Ne.symm h]

/-- The rational 5% channel casts to the real model at `ε = 1/20`. -/
theorem K5_cast_real (a b : DNA) :
    ((K5 a b : ℚ) : ℝ) = baseChannel (1 / 20) a b := by
  unfold K5 baseChannel
  split_ifs <;> norm_num

theorem K5_row_sum (a : DNA) : ∑ y : DNA, K5 a y = 1 := by
  fin_cases a <;> simp [K5, Fin.sum_univ_succ] <;> norm_num

/-- `K5 * M5 = I` entrywise over `ℚ`. -/
theorem K5_mul_M5 (a b : DNA) :
    ∑ y : DNA, K5 a y * M5 y b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K5, M5, Fin.sum_univ_succ] <;> norm_num

/-- `M5 * K5 = I` entrywise over `ℚ`. -/
theorem M5_mul_K5 (a b : DNA) :
    ∑ y : DNA, M5 a y * K5 y b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [M5, K5, Fin.sum_univ_succ] <;> norm_num

/-- Expectation of a rational score at one position, given clean letter `c`
and the 5% channel. -/
def chanExp5 (c : DNA) (f : DNA → ℚ) : ℚ := ∑ y : DNA, K5 c y * f y

/-- The debiased indicator score for prescribed letter `a`. -/
def debias5 (a y : DNA) : ℚ := M5 a y

/-- Unbiasedness of the debiased indicator for one read position:
`E[M5 a Y | clean = c] = 1` if `c = a`, else `0`. -/
theorem chanExp5_debias (c a : DNA) :
    chanExp5 c (debias5 a) = if c = a then 1 else 0 := by
  unfold chanExp5 debias5
  simp_rw [M5_symm a]
  exact K5_mul_M5 c a

/-- Per-symbol second moment of the debiased indicator: `3307/3136` when
the clean letter matches the prescribed letter, `59/3136` when it differs. -/
theorem chanExp5_debias_sq (c a : DNA) :
    chanExp5 c (fun y => (debias5 a y) ^ 2) =
      if c = a then 3307 / 3136 else 59 / 3136 := by
  fin_cases c <;> fin_cases a <;>
    simp [chanExp5, debias5, K5, M5, Fin.sum_univ_succ] <;> norm_num

/-- Per-symbol variance of the debiased indicator. -/
theorem chanVar5_debias (c a : DNA) :
    chanExp5 c (fun y => (debias5 a y) ^ 2) - (chanExp5 c (debias5 a)) ^ 2 =
      if c = a then 171 / 3136 else 59 / 3136 := by
  rw [chanExp5_debias_sq, chanExp5_debias]
  split_ifs <;> norm_num

/-- The debiased score is bounded by `59/56` in absolute value. -/
theorem debias5_abs_le (a y : DNA) : |debias5 a y| ≤ 59 / 56 := by
  unfold debias5 M5
  split_ifs <;> norm_num

/-- Rational product-channel kernel of a clean read word. -/
def readK5 {L : ℕ} (x y : DNARead L) : ℚ := ∏ i : Fin L, K5 (x i) (y i)

/-- Factorisation of finite sums over product types, rational version of
`NoisyReadModel.sum_product`. -/
theorem sum_product_q {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (f : ι → A → ℚ) :
    (∑ x : ι → A, ∏ i, f i (x i)) = ∏ i, ∑ a : A, f i a := by
  classical
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset A)) f
  rw [Fintype.piFinset_univ] at h
  exact h.symm

/-- Read-level unbiasedness: for clean read `x` and target word `w`, the
product debiased score has expectation `1` if `x = w`, else `0`. -/
theorem read_debias_unbiased {L : ℕ} (x w : DNARead L) :
    ∑ y : DNARead L, readK5 x y * ∏ i : Fin L, M5 (w i) (y i) =
      if x = w then 1 else 0 := by
  classical
  have hterm : ∀ y : DNARead L,
      readK5 x y * ∏ i : Fin L, M5 (w i) (y i) =
        ∏ i : Fin L, (K5 (x i) (y i) * M5 (w i) (y i)) := by
    intro y
    unfold readK5
    rw [Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun y _ => hterm y),
    sum_product_q (fun i a => K5 (x i) a * M5 (w i) a)]
  have hfac : ∀ i : Fin L,
      (∑ a : DNA, K5 (x i) a * M5 (w i) a) = if x i = w i then 1 else 0 := by
    intro i
    have h := K5_mul_M5 (x i) (w i)
    simp_rw [M5_symm (w i)] 
    exact h
  rw [Finset.prod_congr rfl (fun i _ => hfac i)]
  by_cases h : x = w
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ w i := by
      by_contra! hn
      exact h (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Read-level second moment: for clean read `z` and scored word `x`, the
expectation of the squared product score is `V` to the number of matching
positions times `U` to the number of differing positions. -/
theorem read_debias_second_moment {L : ℕ} (z x : DNARead L) :
    ∑ y : DNARead L, readK5 z y * (∏ i : Fin L, M5 (x i) (y i)) ^ 2 =
      ∏ i : Fin L, (if z i = x i then 3307 / 3136 else 59 / 3136 : ℚ) := by
  classical
  have hterm : ∀ y : DNARead L,
      readK5 z y * (∏ i : Fin L, M5 (x i) (y i)) ^ 2 =
        ∏ i : Fin L, (K5 (z i) (y i) * (M5 (x i) (y i)) ^ 2) := by
    intro y
    unfold readK5
    rw [sq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [Finset.sum_congr rfl (fun y _ => hterm y),
    sum_product_q (fun i a => K5 (z i) a * (M5 (x i) a) ^ 2)]
  apply Finset.prod_congr rfl
  intro i _
  exact chanExp5_debias_sq (z i) (x i)

#print axioms K5_mul_M5
#print axioms M5_mul_K5
#print axioms chanExp5_debias
#print axioms chanExp5_debias_sq
#print axioms read_debias_unbiased
#print axioms read_debias_second_moment

end AssemblyP1.Noisy5ChannelAlgebra
