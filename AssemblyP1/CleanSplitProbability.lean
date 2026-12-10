import AssemblyP1.FiniteReadRecovery

/-! Exact iid finite-sample splitting for a data-dependent candidate family
selected before the held-out reads are observed. No assertion about
conditional independence after selection is needed. -/
namespace AssemblyP1.CleanSplitProbability
open Finset FiniteReadRecovery
open scoped Classical BigOperators
variable {W : Type*} [Fintype W]

def splitEquiv (n m : ℕ) : (Fin (n+m) → W) ≃ (Fin n → W) × (Fin m → W) where
  toFun r := (fun i => r (Fin.castAdd m i), fun j => r (Fin.natAdd n j))
  invFun a := Fin.append a.1 a.2
  left_inv r := by
    funext i
    induction i using Fin.addCases with
    | left j => simp
    | right j => simp
  right_inv a := by
    ext i <;> simp

theorem eventProb_split (p : W → ℝ) (n m : ℕ)
    (E : (Fin n → W) → (Fin m → W) → Prop) :
    eventProb p (n+m) (fun r => E (fun i => r (Fin.castAdd m i))
        (fun j => r (Fin.natAdd n j))) =
      ∑ a : Fin n → W, tupleLikelihood p n a * eventProb p m (E a) := by
  classical
  unfold eventProb
  calc
    _ = ∑ ab : (Fin n → W) × (Fin m → W),
      if E ab.1 ab.2 then tupleLikelihood p n ab.1 * tupleLikelihood p m ab.2 else 0 := by
        apply Fintype.sum_equiv (splitEquiv n m)
        intro r
        unfold splitEquiv
        dsimp only
        rw [tupleLikelihood, Fin.prod_univ_add]
        rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp

theorem eventProb_le_one (p : W → ℝ) (n : ℕ) (hp : IsPmf p)
    (E : (Fin n → W) → Prop) : eventProb p n E ≤ 1 := by
  classical
  calc
    _ ≤ ∑ r : Fin n → W, tupleLikelihood p n r := by
      unfold eventProb
      apply Finset.sum_le_sum
      intro r _
      split_ifs
      · rfl
      · exact tupleLikelihood_nonneg p n r hp.1
    _ = 1 := by rw [sum_tupleLikelihood, hp.2, one_pow]

/-- A prefix-good event may depend on the entire first block, and the
held-out error event may depend on the chosen prefix. A uniform bound
on every good prefix gives the unconditional sum of the two errors. -/
theorem heldout_bound (p : W → ℝ) (n m : ℕ) (hp : IsPmf p)
    (G : (Fin n → W) → Prop)
    (E : (Fin n → W) → (Fin m → W) → Prop)
    (b : ℝ) (hb : 0 ≤ b) (h : ∀ a, G a → eventProb p m (E a) ≤ b) :
    eventProb p (n+m) (fun r => E (fun i => r (Fin.castAdd m i))
        (fun j => r (Fin.natAdd n j))) ≤ eventProb p n (fun a => ¬ G a) + b := by
  classical
  rw [eventProb_split]
  calc
    _ ≤ ∑ a : Fin n → W, ((if ¬ G a then tupleLikelihood p n a else 0) +
        tupleLikelihood p n a * b) := by
      apply Finset.sum_le_sum
      intro a _
      have ha := tupleLikelihood_nonneg p n a hp.1
      by_cases hg : G a
      · simp only [hg,not_true_eq_false,ite_false,zero_add]
        exact mul_le_mul_of_nonneg_left (h a hg) ha
      · simp only [hg,not_false_eq_true,ite_true]
        have he := mul_le_mul_of_nonneg_left (eventProb_le_one p m hp (E a)) ha
        rw [mul_one] at he
        linarith [mul_nonneg ha hb]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_tupleLikelihood, hp.2, one_pow, one_mul]
      rfl

#print axioms eventProb_split
#print axioms heldout_bound
end AssemblyP1.CleanSplitProbability
