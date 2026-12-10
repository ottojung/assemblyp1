import AssemblyP1.CleanGeneratorBudget
import AssemblyP1.FiniteProductMass

/-! A finite exact pushforward from latent uniform start pairs to
the observed read pairs. The near-generation bound must be a statement
about the observed experiment, not an estimator allowed to see starts. -/
namespace AssemblyP1.CleanPairObservation
open Finset FiniteReadRecovery FiniteProductMass CleanPairProbability
open SourceFaithfulIs ResearchQuestions FiniteReadRecoveryGenome
open CleanNearPair CleanGeneratorBudget DirectSpectrumRecovery
open scoped Classical BigOperators

theorem event_push {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → ℝ) (g : X → Y) (n : ℕ) (E : (Fin n → Y) → Prop) :
    eventProb (fun y => ∑ x, if g x=y then p x else 0) n E =
      eventProb p n (fun r => E (fun i => g (r i))) := by
  classical
  let P := fun _ : Fin n => p
  let g' := fun _ : Fin n => g
  have h := expectation_push P g' (fun r => if E r then (1:ℝ) else 0)
  unfold eventProb
  calc
    _ = ∑ r : Fin n → Y, weight (push P g') r * (if E r then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases he : E r
      · simp only [he,ite_true,mul_one]
        rfl
      · simp only [he,ite_false,mul_zero]
    _ = ∑ r : Fin n → X, weight P r * (if E (fun i => g (r i)) then 1 else 0) := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases he : E (fun i => g (r i)) <;> simp [he,weight,P,tupleLikelihood]

variable (S : DNAGenome) (L : ℕ)

def observePair (a : Fin S.len × Fin S.len) : DNARead L × DNARead L :=
  (S.window L a.1,S.window L a.2)

noncomputable def observedPairLaw (r : DNARead L × DNARead L) : ℝ :=
  circularReadPMF S L r.1 * circularReadPMF S L r.2

theorem pair_push_law (r : DNARead L × DNARead L) :
    (∑ a : Fin S.len × Fin S.len, if observePair S L a=r then pairLaw S.len a else 0) =
      observedPairLaw S L r := by
  classical
  unfold observedPairLaw circularReadPMF pairLaw
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : S.window L a=r.1 <;> by_cases hb : S.window L b=r.2 <;>
    simp [observePair,Prod.ext_iff,ha,hb,pow_two]

/-- Failure of any read-pair candidate generator satisfying the concrete
covering-pair inclusion property. The finite event is on observed pairs. -/
theorem observed_pair_failure (q : ℕ) (hL : L<S.len) (hnear : 2*S.len≤3*L)
    (t : ℝ) (hq : 3*t≤q) (E : (Fin q → DNARead L × DNARead L) → Prop)
    (hE : ∀ a : Fin q → Fin S.len × Fin S.len,
      E (fun i => observePair S L (a i)) →
      ∀ i, ¬ coversNear S.len_pos L (a i).1 (a i).2) :
    eventProb (observedPairLaw S L) q E ≤ Real.exp (-t) := by
  classical
  let p := pairLaw S.len
  let f := observePair S L
  have he : (fun y => ∑ a, if f a=y then p a else 0)=observedPairLaw S L :=
    funext (pair_push_law S L)
  have hp := event_push p f q E
  rw [he] at hp
  rw [hp]
  refine (eventProb_mono p (pairLaw_pmf S.len S.len_pos) q _ _ hE).trans ?_
  have hb := near_pair_budget S.len L q hL hnear t hq
  convert hb using 1
  unfold eventProb
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> rfl

#print axioms event_push
#print axioms pair_push_law
#print axioms observed_pair_failure
end AssemblyP1.CleanPairObservation
