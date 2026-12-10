import AssemblyP1.FiniteReadRecovery

/-!
# Weighted held-out likelihood selection for the clean all-length estimator

The three-block estimator in issue #506 compares approximate penalized
log-likelihoods on its third block. The square-root Markov bound must
include the length-dependent penalty and the score approximation slack.
These lemmas use the actual finite iid tuple probability, including
zero likelihoods. They are a component of the clean proof, not an
end-to-end algorithm or a minimax theorem.
-/

namespace AssemblyP1.CleanWeightedSelection
open Finset FiniteReadRecovery
open scoped Classical BigOperators
variable {W I : Type*} [Fintype W]

/-- A likelihood comparison with multiplicative slack c² has a
square-root likelihood-ratio bound with factor c, even when probabilities vanish. -/
theorem weighted_pair (p q : W → ℝ) (n : ℕ) (hp : IsPmf p) (hq : IsPmf q)
    (c : ℝ) (hc : 0 ≤ c) :
    eventProb p n (fun r => tupleLikelihood p n r ≤ c^2 * tupleLikelihood q n r)
      ≤ c * (hellinger p q)^n := by
  have hfac (r : Fin n → W) :
      Real.sqrt (tupleLikelihood p n r * tupleLikelihood q n r) =
        tupleLikelihood (fun w => Real.sqrt (p w * q w)) n r := by
    unfold tupleLikelihood
    rw [← Finset.prod_mul_distrib, Real.sqrt_prod]
    exact fun i _ => mul_nonneg (hp.1 (r i)) (hq.1 (r i))
  have hpoint (r : Fin n → W) :
      (if tupleLikelihood p n r ≤ c^2 * tupleLikelihood q n r then
        tupleLikelihood p n r else 0) ≤
      c * tupleLikelihood (fun w => Real.sqrt (p w * q w)) n r := by
    rw [← hfac]
    have ha := tupleLikelihood_nonneg p n r hp.1
    have hb := tupleLikelihood_nonneg q n r hq.1
    have hr : 0 ≤ c * Real.sqrt (tupleLikelihood p n r * tupleLikelihood q n r) :=
      mul_nonneg hc (Real.sqrt_nonneg _)
    split_ifs with h
    · apply (sq_le_sq₀ ha hr).mp
      rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hb)]
      nlinarith [mul_le_mul_of_nonneg_left h ha]
    · exact hr
  unfold eventProb
  calc
    _ ≤ ∑ r : Fin n → W, c * tupleLikelihood (fun w => Real.sqrt (p w * q w)) n r :=
      Finset.sum_le_sum (fun r _ => hpoint r)
    _ = c * (hellinger p q)^n := by
      rw [← Finset.mul_sum, sum_tupleLikelihood]
      rfl

/-- Uniform affinity-to-exponential conversion retains the penalty/slack factor. -/
theorem weighted_pair_exp (p q : W → ℝ) (n : ℕ) (hp : IsPmf p) (hq : IsPmf q)
    (c : ℝ) (hc : 0 ≤ c) (d : ℝ) (hd : d ≤ 1 - hellinger p q) :
    eventProb p n (fun r => tupleLikelihood p n r ≤ c^2 * tupleLikelihood q n r)
      ≤ c * Real.exp (-(n:ℝ) * d) := by
  apply (weighted_pair p q n hp hq c hc).trans
  apply mul_le_mul_of_nonneg_left _ hc
  have h : hellinger p q ≤ Real.exp (-d) := by
    linarith [Real.add_one_le_exp (-d)]
  calc
    _ ≤ Real.exp (-d)^n := pow_le_pow_left₀ (hellinger_nonneg p q) h n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Conditional on a fixed generated list, a weighted likelihood union bound
applies to arbitrary candidate indices (not necessarily distinct read laws). -/
theorem weighted_family (p : W → ℝ) (n : ℕ) (hp : IsPmf p)
    (C : Finset I) (q : I → W → ℝ) (c : I → ℝ)
    (hq : ∀ i ∈ C, IsPmf (q i)) (hc : ∀ i ∈ C, 0 ≤ c i) :
    eventProb p n (fun r => ∃ i ∈ C,
      tupleLikelihood p n r ≤ (c i)^2 * tupleLikelihood (q i) n r)
      ≤ ∑ i ∈ C, c i * (hellinger p (q i))^n := by
  classical
  have hpoint (r : Fin n → W) :
      (if ∃ i ∈ C, tupleLikelihood p n r ≤ (c i)^2 * tupleLikelihood (q i) n r
        then tupleLikelihood p n r else 0) ≤
      ∑ i ∈ C, if tupleLikelihood p n r ≤ (c i)^2 * tupleLikelihood (q i) n r
        then tupleLikelihood p n r else 0 := by
    have ha := tupleLikelihood_nonneg p n r hp.1
    have hnon (i : I) (_ : i ∈ C) :
      0 ≤ (if tupleLikelihood p n r ≤ (c i)^2 * tupleLikelihood (q i) n r
          then tupleLikelihood p n r else 0) := by split_ifs <;> positivity
    split_ifs with h
    · obtain ⟨i, hi, hcmp⟩ := h
      have ht := Finset.single_le_sum hnon hi
      simpa only [ite_eq_left hcmp] using ht
    · exact Finset.sum_nonneg hnon
  calc
    _ ≤ ∑ r : Fin n → W, ∑ i ∈ C,
        if tupleLikelihood p n r ≤ (c i)^2 * tupleLikelihood (q i) n r
        then tupleLikelihood p n r else 0 := by
          unfold eventProb
          exact Finset.sum_le_sum (fun r _ => hpoint r)
    _ = ∑ i ∈ C, eventProb p n (fun r =>
          tupleLikelihood p n r ≤ (c i)^2 * tupleLikelihood (q i) n r) := by
          rw [Finset.sum_comm]
          rfl
    _ ≤ _ := Finset.sum_le_sum (fun i hi => weighted_pair p (q i) n hp (hq i hi) (c i) (hc i hi))

/-- A positive coordinate missing in the other law forces an affinity gap
of at least half its mass. This is the different-support part of the
clean candidate selection argument. -/
theorem missing_coordinate_gap (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (w : W) (hzero : q w = 0) :
    p w / 2 ≤ 1 - hellinger p q := by
  have h := hellinger_sq_identity p q hp.1 hq.1 hp.2 hq.2
  have hw := Finset.single_le_sum
    (f := fun x : W => (Real.sqrt (p x) - Real.sqrt (q x))^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ w)
  rw [hzero, Real.sqrt_zero, sub_zero, Real.sq_sqrt (hp.1 w), h] at hw
  linarith

#print axioms weighted_pair
#print axioms weighted_pair_exp
#print axioms weighted_family
#print axioms missing_coordinate_gap
end AssemblyP1.CleanWeightedSelection
