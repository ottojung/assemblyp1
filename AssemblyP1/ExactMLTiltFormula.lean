import AssemblyP1.OneSidedTilt
import AssemblyP1.OneSidedExactRate
import AssemblyP1.NoisyReadModel
import AssemblyP1.ExactMLFiniteRisk

/-! Exact likelihood-ratio tail probability under exponential tilting.
The expression is valid at support boundaries, not merely for full support. -/
namespace AssemblyP1.ExactMLTiltFormula

open FiniteReadRecovery OneSidedTilt OneSidedExactRate Finset
open scoped BigOperators Classical

variable {W : Type*} [Fintype W]

/-- The exact finite-n probability, including ties, expressed under the
tilted iid distribution. On zero-mass tuples the logarithm convention
does not affect either weighted sum. -/
theorem pair_error_tilt_exact (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (t : ℝ) (hM : 0 < M p q t) (n : ℕ) :
    pairError p q n =
      (M p q t)^n *
        ∑ r : Fin n → W, if 0 ≤ ∑ i : Fin n, logRatio p q (r i) then
          tupleLikelihood (tilted p q t) n r *
            Real.exp (-t * ∑ i : Fin n, logRatio p q (r i)) else 0 := by
  classical
  unfold pairError eventProb
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  by_cases hc : ∀ i : Fin n, 0 < p (r i) ∧ 0 < q (r i)
  · have hpp : 0 < tupleLikelihood p n r := prod_pos (fun i _ => (hc i).1)
    have hratio : Real.exp (∑ i : Fin n, logRatio p q (r i)) =
        tupleLikelihood q n r / tupleLikelihood p n r := by
      rw [Real.exp_sum]
      unfold tupleLikelihood
      rw [← prod_div_distrib]
      apply prod_congr rfl
      intro i _
      exact Real.exp_log (div_pos (hc i).2 (hc i).1)
    have hcmp : tupleLikelihood p n r ≤ tupleLikelihood q n r ↔
        0 ≤ ∑ i : Fin n, logRatio p q (r i) := by
      rw [← Real.exp_le_exp (x := 0), Real.exp_zero, hratio]
      rw [le_div_iff₀ hpp, one_mul]
    have htilt : tupleLikelihood (tilted p q t) n r =
        tupleLikelihood p n r *
          Real.exp (t * ∑ i : Fin n, logRatio p q (r i)) / (M p q t)^n := by
      unfold tupleLikelihood tilted
      rw [prod_div_distrib]
      congr 1
      · have he (i : Fin n) : term p q (r i) t =
          p (r i) * Real.exp (t * logRatio p q (r i)) := by simp [term,hc i]
        simp_rw [he]
        rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      · simp
    by_cases h : 0 ≤ ∑ i : Fin n, logRatio p q (r i)
    · simp only [h, (hcmp.mpr h), ↓reduceIte, htilt]
      have hpow : (M p q t)^n ≠ 0 := pow_ne_zero _ hM.ne'
      have hexp : Real.exp (t * ∑ i : Fin n, logRatio p q (r i)) *
          Real.exp (-t * ∑ i : Fin n, logRatio p q (r i)) = 1 := by
        rw [← Real.exp_add, show t * (∑ i : Fin n, logRatio p q (r i)) +
          -t * (∑ i : Fin n, logRatio p q (r i)) = 0 by ring, Real.exp_zero]
      calc
        _ = tupleLikelihood p n r * 1 := by ring
        _ = tupleLikelihood p n r * (Real.exp (t * ∑ i : Fin n, logRatio p q (r i)) *
            Real.exp (-t * ∑ i : Fin n, logRatio p q (r i))) := by rw [hexp]
        _ = _ := by field_simp
    · simp [h, hcmp]
  · push Not at hc
    obtain ⟨i,hi⟩ := hc
    have htzero : tupleLikelihood (tilted p q t) n r = 0 := by
      unfold tupleLikelihood
      apply prod_eq_zero (mem_univ i)
      have hn : ¬ (0 < p (r i) ∧ 0 < q (r i)) := fun h =>
        (not_lt_of_ge (hi h.1)) h.2
      simp [tilted,term,hn]
    have hfailzero : (if tupleLikelihood p n r ≤ tupleLikelihood q n r
        then tupleLikelihood p n r else 0) = 0 := by
      by_cases hpi : 0 < p (r i)
      · have hqi : q (r i) = 0 := le_antisymm (hi hpi) (hq.1 _)
        have hqzero : tupleLikelihood q n r = 0 := prod_eq_zero (mem_univ i) hqi
        rw [hqzero]
        split_ifs with h
        · exact le_antisymm h (tupleLikelihood_nonneg p n r hp.1)
        · rfl
      · have hpzero : tupleLikelihood p n r = 0 :=
          prod_eq_zero (mem_univ i) (le_antisymm (le_of_not_gt hpi) (hp.1 _))
        simp [hpzero]
    simp [hfailzero,htzero]

section DNA

open ResearchQuestions NoisyReadModel

/-- The same exact identity for actual noisy circular reads and exact
multiset likelihood. This includes the error-free model at rate zero. -/
theorem noisy_pair_error_tilt_exact (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (S D : DNAGenome) (L n : ℕ) (R : NoisyPopulation ε S L) (t : ℝ)
    (hM : 0 < M (noisyLaw ε S L) (noisyLaw ε D L) t) :
    R.probability n (fun r => noisyMultinomialLikelihood ε S L n r ≤
      noisyMultinomialLikelihood ε D L n r) =
      (M (noisyLaw ε S L) (noisyLaw ε D L) t)^n *
        ∑ r : Fin n → DNARead L,
          if 0 ≤ ∑ i : Fin n, logRatio (noisyLaw ε S L) (noisyLaw ε D L) (r i)
          then tupleLikelihood (tilted (noisyLaw ε S L) (noisyLaw ε D L) t) n r *
            Real.exp (-t * ∑ i : Fin n,
              logRatio (noisyLaw ε S L) (noisyLaw ε D L) (r i))
          else 0 := by
  have he : R.probability n (fun r => noisyMultinomialLikelihood ε S L n r ≤
      noisyMultinomialLikelihood ε D L n r) =
      pairError (noisyLaw ε S L) (noisyLaw ε D L) n := by
    unfold NoisyPopulation.probability pairError eventProb
    apply Finset.sum_congr rfl
    intro r _
    simp only [noisy_exact_le_iff_tuple_le ε S D L n r]
  rw [he]
  exact pair_error_tilt_exact _ _ (noisyLaw_isPmf ε h0 h1 S L)
    (noisyLaw_isPmf ε h0 h1 D L) t hM n

end DNA

#print axioms pair_error_tilt_exact
#print axioms noisy_pair_error_tilt_exact

end AssemblyP1.ExactMLTiltFormula
