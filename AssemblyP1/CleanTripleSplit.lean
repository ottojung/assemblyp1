import AssemblyP1.CleanPairFlatten

/-! The three-block experiment: condition on each good training prefix,
without conditioning on the data-dependent full-length shortcut. -/
namespace AssemblyP1.CleanTripleSplit
open Finset FiniteReadRecovery CleanSplitProbability
open scoped Classical BigOperators
variable {W : Type*} [Fintype W]

def block1 {a b c : ℕ} (r : Fin (a+(b+c)) → W) : Fin a → W :=
  fun i => r (Fin.castAdd (b+c) i)

def block2 {a b c : ℕ} (r : Fin (a+(b+c)) → W) : Fin b → W :=
  fun i => r (Fin.natAdd a (Fin.castAdd c i))

def block3 {a b c : ℕ} (r : Fin (a+(b+c)) → W) : Fin c → W :=
  fun i => r (Fin.natAdd a (Fin.natAdd b i))

theorem triple_bound (p : W → ℝ) (hp : IsPmf p) (a b c : ℕ)
    (G1 : (Fin a → W) → Prop) (G2 : (Fin b → W) → Prop)
    (E : (Fin a → W) → (Fin b → W) → (Fin c → W) → Prop)
    (v : ℝ) (hv : 0≤v)
    (h : ∀ x y, G1 x → G2 y → eventProb p c (E x y)≤v) :
    eventProb p (a+(b+c)) (fun r => E (block1 r) (block2 r) (block3 r)) ≤
      eventProb p a (fun x => ¬G1 x)+eventProb p b (fun y => ¬G2 y)+v := by
  classical
  have hnon : 0≤eventProb p b (fun y => ¬G2 y) := by
    unfold eventProb
    apply Finset.sum_nonneg
    intro r _
    split_ifs
    · exact tupleLikelihood_nonneg p b r hp.1
    · rfl
  have hinner (x : Fin a → W) (hx : G1 x) :
      eventProb p (b+c) (fun r => E x (fun i => r (Fin.castAdd c i))
        (fun j => r (Fin.natAdd b j))) ≤ eventProb p b (fun y => ¬G2 y)+v :=
    heldout_bound p b c hp G2 (E x) v hv (fun y hy => h x y hx hy)
  have hout := heldout_bound p a (b+c) hp G1
    (fun x r => E x (fun i => r (Fin.castAdd c i)) (fun j => r (Fin.natAdd b j)))
    (eventProb p b (fun y => ¬G2 y)+v) (add_nonneg hnon hv) hinner
  calc
    _ ≤ eventProb p a (fun x => ¬G1 x)+(eventProb p b (fun y => ¬G2 y)+v) := hout
    _ = _ := by ring

/-- A zero-likelihood training tuple is an event of probability zero. -/
theorem zero_likelihood_event (p : W → ℝ) (n : ℕ) :
    eventProb p n (fun r => tupleLikelihood p n r=0) = 0 := by
  classical
  unfold eventProb
  apply Finset.sum_eq_zero
  intro r _
  split_ifs with h
  · exact h
  · rfl

/-- Requiring the training block to have positive likelihood does
not add any probability cost. -/
theorem require_nonzero (p : W → ℝ) (_hp : IsPmf p) (n : ℕ)
    (G : (Fin n → W) → Prop) :
    eventProb p n (fun r => ¬(G r ∧ tupleLikelihood p n r≠0)) ≤
      eventProb p n (fun r => ¬G r) := by
  classical
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases h : tupleLikelihood p n r=0
  · simp [h]
  · by_cases hg : G r <;> simp [h,hg]

#print axioms triple_bound
#print axioms zero_likelihood_event
#print axioms require_nonzero
end AssemblyP1.CleanTripleSplit
