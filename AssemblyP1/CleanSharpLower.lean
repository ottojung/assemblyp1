import AssemblyP1.UnbridgeableIdentifiability
import AssemblyP1.AssemblyMinimax
import AssemblyP1.EmpiricalDivergence
import AssemblyP1.CleanFullLength
import AssemblyP1.SingletonLengthSeparation

/-! Clean uniform minimax lower bound (Milestone 1, lower-bound half).

Target from `docs/research/clean-sharp-all-lengths-506.md` and
`docs/research/unknown-length-minimax-506.md`: for `B > L ≥ 2` and
`0 < δ ≤ 1/8`, with primitive singleton one-C circular genomes of adjacent
lengths `B-1` and `B`,

  `N* ≥ c · B^2 (B-L)/L · log(1/δ)`

for an absolute `c`. No noisy work. This file proves the information-theoretic
core with exact constants; the genome-counting bridge is stated with explicit
hypotheses so remaining gaps are visible without `sorry`/`axiom`.
-/

namespace AssemblyP1.CleanSharpLower

open Finset FiniteReadRecovery EmpiricalDivergence AssemblyMinimax
open SourceFaithfulIs ResearchQuestions
open scoped Classical BigOperators

variable {W : Type*} [Fintype W]

/-- KL is bounded by chi-square when `p ≪ q`. The pointwise bound carries the
exact `(p - q)` correction; it sums to zero since both are pmfs. -/
theorem kl_le_chiSq (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hsupp : ∀ w, 0 < p w → 0 < q w) :
    divergence p q ≤ ∑ w, (p w - q w) ^ 2 / q w := by
  rw [divergence_eq_log p q hp hq]
  have hpoint (w : W) :
      p w * (Real.log (p w) - Real.log (q w)) ≤
        (p w - q w) ^ 2 / q w + (p w - q w) := by
    by_cases hpw : p w = 0
    · rw [hpw, zero_mul]
      by_cases hqw : q w = 0
      · simp [hqw]
      · have hqw' : 0 < q w := lt_of_le_of_ne (hq.1 w) (Ne.symm hqw)
        have hz : (0 - q w) ^ 2 / q w + (0 - q w) = 0 := by
          field_simp [hqw'.ne']
          ring
        rw [hz]
    · have hpw' : 0 < p w := lt_of_le_of_ne (hp.1 w) (Ne.symm hpw)
      have hqw' : 0 < q w := hsupp w hpw'
      have hlog : Real.log (p w) - Real.log (q w) = Real.log (p w / q w) := by
        rw [Real.log_div hpw hqw'.ne']
      rw [hlog]
      have hle : Real.log (p w / q w) ≤ p w / q w - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hpw' hqw')
      have hmul := mul_le_mul_of_nonneg_left hle hpw'.le
      have heq : p w * (p w / q w - 1) = (p w - q w) ^ 2 / q w + (p w - q w) := by
        field_simp [hqw'.ne']
        ring
      rw [heq] at hmul
      exact hmul
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hpoint w)
  have hcorr : ∑ w : W, ((p w - q w) ^ 2 / q w + (p w - q w)) =
      (∑ w : W, (p w - q w) ^ 2 / q w) + (∑ w : W, (p w - q w)) := by
    rw [Finset.sum_add_distrib]
  have hzero : ∑ w : W, (p w - q w) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  rw [hcorr, hzero, add_zero] at hsum
  exact hsum

/-- Elementary log lower bound on `[0, 1/2]`, from `exp t ≥ 1 + t` only. -/
theorem log_one_sub_ge (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  have h12 : 0 < 1 + 2 * x := by positivity
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
    linarith [Real.add_one_le_exp (2 * x)]
  have hmul : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith [sq_nonneg x]
  have hexp_neg : Real.exp (-(2 * x)) ≤ 1 - x := by
    have h1 : Real.exp (-(2 * x)) = 1 / Real.exp (2 * x) := by
      rw [one_div, ← Real.exp_neg]
    rw [h1]
    have h2 : 1 / Real.exp (2 * x) ≤ 1 / (1 + 2 * x) :=
      one_div_le_one_div_of_le h12 hexp
    have h3 : 1 / (1 + 2 * x) ≤ 1 - x := by
      rw [div_le_iff₀ h12]
      linarith [hmul]
    exact h2.trans h3
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_neg
  rw [Real.log_exp] at hlog
  linarith

/-- Affinity is at least `exp(-KL/2 · 2)` = `exp(-KL)` when KL ≤ 1. -/
theorem affinity_ge_exp_neg_kl (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hsupp : ∀ w, 0 < p w → 0 < q w)
    (c : ℝ) (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hkl : divergence p q ≤ c) :
    Real.exp (-c) ≤ hellinger p q := by
  have hgap : 2 * (1 - hellinger p q) ≤ divergence p q :=
    divergence_ge_hellinger p q hp hq hsupp
  have hle1 : 1 - hellinger p q ≤ c / 2 := by linarith
  have hrho1 : hellinger p q ≤ 1 := hellinger_le_one p q hp hq
  set ρ := hellinger p q with hρ
  have hx0 : 0 ≤ 1 - ρ := by linarith [hellinger_nonneg p q]
  have hx1 : 1 - ρ ≤ 1 / 2 := by linarith
  have hlog : -2 * (1 - ρ) ≤ Real.log ρ := by
    have h := log_one_sub_ge (1 - ρ) hx0 hx1
    rwa [show 1 - (1 - ρ) = ρ by ring] at h
  have hρpos : 0 < ρ := by
    by_contra! h
    have hz : ρ = 0 := le_antisymm h (hellinger_nonneg p q)
    rw [hz] at hx1
    norm_num at hx1
  have hlog2 : -c ≤ Real.log ρ := by linarith
  have hexp := Real.exp_le_exp.mpr hlog2
  rwa [Real.exp_log hρpos] at hexp

/-- Single-letter KL `c > 0` forces `n ≥ log(1/(4δ)) / (2c)` for any randomized
binary test with maximal error at most `δ`. -/
theorem kl_testing_lower (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hsupp : ∀ w, 0 < p w → 0 < q w)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (hkl : divergence p q ≤ c)
    (n : ℕ) (f : (Fin n → W) → ℝ) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ)
    (herr : max (∑ t, tupleLikelihood p n t * (1 - f t))
      (∑ t, tupleLikelihood q n t * f t) ≤ δ) :
    Real.log (1 / (4 * δ)) / (2 * c) ≤ (n : ℝ) := by
  have haff := iid_binary_risk p q hp hq n f hf
  have hρn : (hellinger p q) ^ (2 * n) / 4 ≤ δ := le_trans haff herr
  have hρn4 : (hellinger p q) ^ (2 * n) ≤ 4 * δ := by linarith
  have hexp : Real.exp (-c) ≤ hellinger p q :=
    affinity_ge_exp_neg_kl p q hp hq hsupp c hc0.le hc1 hkl
  have hexp_n : Real.exp (-(2 * c * (n : ℝ))) ≤ (hellinger p q) ^ (2 * n) := by
    have h1 : Real.exp (-(2 * c * (n : ℝ))) = (Real.exp (-c)) ^ (2 * n) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp (2 * n)
  have h2 : Real.exp (-(2 * c * (n : ℝ))) ≤ 4 * δ :=
    hexp_n.trans hρn4
  have h4δ : 0 < 4 * δ := by positivity
  have hlog := Real.log_le_log (Real.exp_pos _) h2
  rw [Real.log_exp] at hlog
  have hneg : -(2 * c * (n : ℝ)) ≤ Real.log (4 * δ) := hlog
  have hinv : Real.log (1 / (4 * δ)) = -Real.log (4 * δ) := by
    rw [one_div, Real.log_inv]
  rw [hinv]
  have hcpos : 0 < 2 * c := by positivity
  rw [div_le_iff₀ hcpos]
  linarith

#print axioms kl_le_chiSq
#print axioms log_one_sub_ge
#print axioms affinity_ge_exp_neg_kl
#print axioms kl_testing_lower

end AssemblyP1.CleanSharpLower
