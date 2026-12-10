import AssemblyP1.CleanNearPair
import AssemblyP1.CleanSplitProbability

/-! Independent latent uniform starts for the near-full generator. -/
namespace AssemblyP1.CleanPairProbability
open Finset FiniteReadRecovery CleanNearPair
open scoped Classical BigOperators
variable {W : Type*} [Fintype W]

/-- Exact probability that all independent draws lie in an event. -/
theorem all_in_event (p : W → ℝ) (n : ℕ) (A : W → Prop) :
    eventProb p n (fun r => ∀ i, A (r i)) =
      (∑ w : W, if A w then p w else 0)^n := by
  classical
  rw [← sum_tupleLikelihood (fun w => if A w then p w else 0) n]
  unfold eventProb
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : ∀ i, A (r i)
  · rw [ite_eq_left h]
    unfold tupleLikelihood
    apply Finset.prod_congr rfl
    intro i _
    simp [h i]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    unfold tupleLikelihood
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- For iid draws the probability of avoiding an event is exactly the
appropriate power of its one-draw complement mass. -/
theorem avoid_event_bound (p : W → ℝ) (n : ℕ) (hp : IsPmf p)
    (A : W → Prop) (c : ℝ) (hc : c ≤ ∑ w : W, if A w then p w else 0) :
    eventProb p n (fun r => ∀ i, ¬ A (r i)) ≤ (1-c)^n := by
  classical
  have havoid : eventProb p n (fun r => ∀ i, ¬ A (r i)) =
      (∑ w : W, if ¬ A w then p w else 0)^n := by
    convert all_in_event p n (fun w => ¬ A w) using 1
    · unfold eventProb
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> rfl
    · congr 1
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> rfl
  rw [havoid]
  have hsum : (∑ w : W, if ¬ A w then p w else 0) +
      (∑ w : W, if A w then p w else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hp.2]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : A w <;> simp [h]
  have hn : 0 ≤ ∑ w : W, if ¬ A w then p w else 0 := by
    apply Finset.sum_nonneg
    intro w _
    by_cases h : A w <;> simp [h, hp.1 w]
  exact pow_le_pow_left₀ hn (by linarith) n

/-- Independent pairs of uniform starts have the normalized product law. -/
noncomputable def pairLaw (G : ℕ) (_ : Fin G × Fin G) : ℝ :=
  (1/(G:ℝ))^2

theorem pairLaw_pmf (G : ℕ) (hG : 0<G) : IsPmf (pairLaw G) := by
  constructor
  · intro w
    unfold pairLaw
    positivity
  · unfold pairLaw
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    have hG' : (G:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hG)
    field_simp

theorem pair_cover_mass (G L : ℕ) (hL : L<G) (hnear : 2*G≤3*L) :
    (1:ℝ)/3 ≤ ∑ w : Fin G × Fin G,
      if coversNear (by omega : 0<G) L w.1 w.2 then pairLaw G w else 0 := by
  classical
  have hG : 0 < (G:ℝ) := by exact_mod_cast (show 0<G by omega)
  rw [Fintype.sum_prod_type]
  have ha (a : Fin G) : (1:ℝ)/(3*(G:ℝ)) ≤ ∑ b : Fin G,
      if coversNear (by omega : 0<G) L a b then pairLaw G (a,b) else 0 := by
    unfold pairLaw
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hc := covering_start_fraction G L hL hnear a
    have hh := mul_le_mul_of_nonneg_right hc (show 0≤1/(G:ℝ) by positivity)
    convert hh using 1 <;> ring
  calc
    _ = ∑ _ : Fin G, (1:ℝ)/(3*(G:ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    _ ≤ _ := Finset.sum_le_sum (fun a _ => ha a)

/-- Actual probability that q independent pairs all fail to cover. -/
theorem no_cover_pair_bound (G L q : ℕ) (hL : L<G) (hnear : 2*G≤3*L) :
    eventProb (pairLaw G) q (fun r => ∀ i,
      ¬ coversNear (by omega : 0<G) L (r i).1 (r i).2) ≤ (2/3:ℝ)^q := by
  classical
  have h := avoid_event_bound (pairLaw G) q (pairLaw_pmf G (by omega))
      (fun w => coversNear (by omega : 0<G) L w.1 w.2) (1/3)
      (pair_cover_mass G L hL hnear)
  convert h using 1; norm_num

#print axioms all_in_event
#print axioms pair_cover_mass
#print axioms no_cover_pair_bound
end AssemblyP1.CleanPairProbability
