import AssemblyP1.FiniteReadRecovery

/-! Conditioning the finite-sample likelihood error bound on any
positive-probability event, in particular the truth's bridging event.
No change of the candidate family or prior is involved. -/
namespace AssemblyP1.ConditionalBridgingError
open FiniteReadRecovery
open scoped BigOperators Classical

variable {W : Type*} [Fintype W]

noncomputable def conditionalEventProb (p : W → ℝ) (n : ℕ)
    (E B : (Fin n → W) → Prop) : ℝ :=
  eventProb p n (fun t => E t ∧ B t) / eventProb p n B

theorem eventProb_inter_le (p : W → ℝ) (n : ℕ)
    (E B : (Fin n → W) → Prop) (hp : IsPmf p) :
    eventProb p n (fun t => E t ∧ B t) ≤ eventProb p n E := by
  unfold eventProb
  apply Finset.sum_le_sum
  intro t _
  have hn := tupleLikelihood_nonneg p n t hp.1
  by_cases hE : E t <;> by_cases hB : B t <;> simp [hE,hB,hn]

theorem conditional_le_unconditional_div (p : W → ℝ) (n : ℕ)
    (E B : (Fin n → W) → Prop) (hp : IsPmf p)
    (hB : 0 < eventProb p n B) :
    conditionalEventProb p n E B ≤ eventProb p n E / eventProb p n B :=
  div_le_div_of_nonneg_right (eventProb_inter_le p n E B hp) hB.le

theorem conditional_wrong_le_affinity_sum (p : W → ℝ) (Θ : Finset (W → ℝ))
    (n : ℕ) (B : (Fin n → W) → Prop)
    (hp : IsPmf p) (hq : ∀ q ∈ Θ, IsPmf q)
    (hB : 0 < eventProb p n B) :
    conditionalEventProb p n (wrongEvent p Θ n) B ≤
      (∑ q ∈ Θ, hellinger p q ^ n) / eventProb p n B := by
  apply (conditional_le_unconditional_div p n _ B hp hB).trans
  apply div_le_div_of_nonneg_right _ hB.le
  exact (eventProb_wrong_le_sum p Θ n hp).trans
    (Finset.sum_le_sum (fun q hqΘ => eventProb_pairwise p q n hp (hq q hqΘ)))

#print axioms conditional_wrong_le_affinity_sum
end AssemblyP1.ConditionalBridgingError
