import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic

/-!
# Finite likelihood-ratio Markov inequality

This module formalizes the soundness step of the length-ordered tournament
(`docs/research/length-ordered-tournament-506.md`, Lemma 2(a), "truth not beaten
(Markov)"): for a true read law `p` and any rival law `q` with total mass at
most 1, the `p`-mass of outcomes whose likelihood ratio `q/p` is at least `Q` is
at most `1/Q`.

The proof is the finite Markov/union-bound argument from the note: on the
ratio-large set, `p ω ≤ q ω / Q`, so the `p`-mass there is bounded by
`(1/Q) * ∑ q ω ≤ 1/Q`. No measure theory is used: everything is a finite sum
over a `Fintype`.

This is a small generic lemma intended as a Lean endpoint for the soundness
direction only; it does not formalize completeness, the tournament algorithm,
or the noisy read model.
-/

namespace AssemblyP1.LikelihoodRatioMarkov

open scoped BigOperators

/-- Finite Markov inequality for a likelihood ratio: if `q` has total mass at
most `1` and `p, q` are nonnegative, then the `p`-mass of outcomes with
`Q * p ω ≤ q ω` is at most `1 / Q`. This is the finite form of the Lemma 2(a)
soundness bound in `length-ordered-tournament-506.md`. -/
theorem lr_markov {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ)
    (_hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hq1 : ∑ ω, q ω ≤ 1) (Q : ℝ) (hQ : 0 < Q) :
    ∑ ω ∈ Finset.univ.filter (fun ω => Q * p ω ≤ q ω), p ω ≤ 1 / Q := by
  classical
  let s := Finset.univ.filter (fun ω => Q * p ω ≤ q ω)
  have hsumQ : Q * ∑ ω ∈ s, p ω ≤ ∑ ω ∈ s, q ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro ω hω
    exact (Finset.mem_filter.mp hω).2
  have hsq : ∑ ω ∈ s, q ω ≤ ∑ ω, q ω := by
    calc ∑ ω ∈ s, q ω
        ≤ ∑ ω ∈ s, q ω + ∑ ω ∈ sᶜ, q ω := by
            exact le_add_of_nonneg_right (Finset.sum_nonneg (fun ω _ => hq ω))
      _ = ∑ ω, q ω := by
            rw [Finset.sum_add_sum_compl]
  have hmain : Q * ∑ ω ∈ s, p ω ≤ 1 := le_trans (le_trans hsumQ hsq) hq1
  exact (le_div_iff₀ hQ).2 (by simpa [mul_comm] using hmain)

/-- Product weights on `Fin n → Ω` sum to the `n`-th power of the one-read sum.
This is the finite Fubini/product-sum identity used to lift `lr_markov` from one
read to `n` independent reads. -/
theorem sum_prod_pi_eq_pow {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) (n : ℕ) :
    ∑ y : Fin n → Ω, ∏ i : Fin n, q (y i) = (∑ ω, q ω) ^ n := by
  classical
  -- `Fintype.prod_sum` gives `∏ i, ∑ ω, q ω = ∑ y, ∏ i, q (y i)`.
  have h := (Fintype.prod_sum (κ := fun _ : Fin n => Ω) (f := fun _ ω => q ω))
  -- h : ∏ i : Fin n, ∑ j : Ω, q j = ∑ x : Fin n → Ω, ∏ i : Fin n, q (x i)
  simpa using h.symm

/-- The n-read (product) likelihood-ratio Markov bound. For one-read laws
`p, q : Ω → ℝ` with total mass `1`, the product law on `Fin n → Ω` induced by
`p` assigns mass at most `1 / Q` to read vectors whose product likelihood ratio
`∏ q(y_i) / ∏ p(y_i)` is at least `Q`. This is the finite n-read form of the
Lemma 2(a) soundness step. -/
theorem lr_markov_pi {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (_hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1) (n : ℕ) (Q : ℝ) (hQ : 0 < Q) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → Ω =>
        Q * (∏ i : Fin n, p (y i)) ≤ ∏ i : Fin n, q (y i)),
      ∏ i : Fin n, p (y i) ≤ 1 / Q := by
  classical
  let P : (Fin n → Ω) → ℝ := fun y => ∏ i : Fin n, p (y i)
  let Qw : (Fin n → Ω) → ℝ := fun y => ∏ i : Fin n, q (y i)
  have hP : ∀ y, 0 ≤ P y := by
    intro y
    exact Finset.prod_nonneg (fun i _ => hp (y i))
  have hQw : ∀ y, 0 ≤ Qw y := by
    intro y
    exact Finset.prod_nonneg (fun i _ => hq (y i))
  have hQw1 : ∑ y, Qw y ≤ 1 := by
    have hsum : ∑ y : Fin n → Ω, Qw y = (∑ ω, q ω) ^ n := by
      simpa [Qw] using (sum_prod_pi_eq_pow (Ω := Ω) q n)
    have hpow : (∑ ω, q ω) ^ n = 1 := by simp [hq1]
    exact le_of_eq (hsum.trans hpow)
  have hmain := lr_markov (Ω := Fin n → Ω) P Qw hP hQw hQw1 Q hQ
  simpa [P, Qw] using hmain

/-- Sanity check: the one-read case is the same bound. -/
theorem lr_markov_one {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hq1 : ∑ ω, q ω ≤ 1) (Q : ℝ) (hQ : 0 < Q) :
    ∑ ω ∈ Finset.univ.filter (fun ω => Q * p ω ≤ q ω), p ω ≤ 1 / Q :=
  lr_markov p q hp hq hq1 Q hQ

/-- Sub-pmf product Markov bound (repair of R-MU-2): the same bound as
`lr_markov_pi`, but requiring only `∑ q ω ≤ 1` (sub-probability mass) for the
rival law `q`, instead of `∑ q ω = 1`. This is the form needed for the
LO-P soundness step, where rival read laws may have total mass at most 1. -/
theorem lr_markov_pi_subpmf {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (_hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω ≤ 1) (n : ℕ) (Q : ℝ) (hQ : 0 < Q) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → Ω =>
        Q * (∏ i : Fin n, p (y i)) ≤ ∏ i : Fin n, q (y i)),
      ∏ i : Fin n, p (y i) ≤ 1 / Q := by
  classical
  let P : (Fin n → Ω) → ℝ := fun y => ∏ i : Fin n, p (y i)
  let Qw : (Fin n → Ω) → ℝ := fun y => ∏ i : Fin n, q (y i)
  have hP : ∀ y, 0 ≤ P y := by
    intro y
    exact Finset.prod_nonneg (fun i _ => hp (y i))
  have hQw : ∀ y, 0 ≤ Qw y := by
    intro y
    exact Finset.prod_nonneg (fun i _ => hq (y i))
  have hmass : 0 ≤ ∑ ω, q ω := Finset.sum_nonneg (fun ω _ => hq ω)
  have hQw1 : ∑ y, Qw y ≤ 1 := by
    have hsum : ∑ y : Fin n → Ω, Qw y = (∑ ω, q ω) ^ n := by
      simpa [Qw] using (sum_prod_pi_eq_pow (Ω := Ω) q n)
    have hpow : (∑ ω, q ω) ^ n ≤ 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
          have hstep : (∑ ω, q ω) ^ (n + 1) =
              (∑ ω, q ω) ^ n * (∑ ω, q ω) := pow_succ _ _
          rw [hstep]
          have hmul : (∑ ω, q ω) ^ n * (∑ ω, q ω) ≤
              (∑ ω, q ω) ^ n * 1 := by
            exact mul_le_mul_of_nonneg_left hq1 (pow_nonneg hmass n)
          have hmul2 : (∑ ω, q ω) ^ n * 1 = (∑ ω, q ω) ^ n := mul_one _
          rw [hmul2] at hmul
          exact le_trans hmul ih
    exact le_trans (le_of_eq hsum) hpow
  have hmain := lr_markov (Ω := Fin n → Ω) P Qw hP hQw hQw1 Q hQ
  simpa [P, Qw] using hmain

#print axioms lr_markov
#print axioms lr_markov_pi
#print axioms lr_markov_pi_subpmf

end AssemblyP1.LikelihoodRatioMarkov
