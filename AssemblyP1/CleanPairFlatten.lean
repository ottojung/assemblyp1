import AssemblyP1.CleanPairObservation

/-! Disjoint pairs of an iid read tuple are iid under the product
read-pair law; the unused first-block suffix does not affect this bound. -/
namespace AssemblyP1.CleanPairFlatten
open Finset FiniteReadRecovery CleanSplitProbability
open scoped Classical BigOperators
variable {W : Type*} [Fintype W]

def pairs {q : ℕ} (r : Fin (q*2) → W) : Fin q → W × W :=
  fun i => (r (finProdFinEquiv (i,0)),r (finProdFinEquiv (i,1)))

def pairsEquiv (q : ℕ) : (Fin (q*2) → W) ≃ (Fin q → W × W) where
  toFun := pairs
  invFun a j := if (finProdFinEquiv.symm j).2=0 then
    (a (finProdFinEquiv.symm j).1).1 else (a (finProdFinEquiv.symm j).1).2
  left_inv r := by
    funext j
    cases he : (finProdFinEquiv (m:=q) (n:=2)).symm j with
    | mk i k =>
      have hj : finProdFinEquiv (i,k)=j := by
        rw [←he, Equiv.apply_symm_apply]
      change (if (finProdFinEquiv.symm j).2=0 then _ else _) = _
      rw [he, ←hj]
      simp only [Equiv.symm_apply_apply]
      fin_cases k <;> simp [pairs]
  right_inv a := by
    funext i
    simp [pairs]

omit [Fintype W] in theorem pairs_weight (p : W → ℝ) (q : ℕ) (r : Fin (q*2) → W) :
    tupleLikelihood p (q*2) r =
      tupleLikelihood (fun a : W×W => p a.1*p a.2) q (pairs r) := by
  unfold tupleLikelihood
  rw [← (finProdFinEquiv (m:=q) (n:=2)).prod_comp,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_two]
  rfl

theorem pairs_event (p : W → ℝ) (q : ℕ) (E : (Fin q → W×W) → Prop) :
    eventProb p (q*2) (fun r => E (pairs r)) =
      eventProb (fun a : W×W => p a.1*p a.2) q E := by
  classical
  unfold eventProb
  apply Fintype.sum_equiv (pairsEquiv q)
  intro r
  change (if E (pairs r) then tupleLikelihood p (q*2) r else 0) =
    (if E (pairs r) then tupleLikelihood _ q (pairs r) else 0)
  rw [pairs_weight]

theorem prefix_event (p : W → ℝ) (hp : IsPmf p) (n m : ℕ)
    (E : (Fin n → W) → Prop) :
    eventProb p (n+m) (fun r => E (fun i => r (Fin.castAdd m i))) =
      eventProb p n E := by
  classical
  have h := eventProb_split p n m (fun a _ => E a)
  have he (a : Fin n → W) : eventProb p m (fun _ => E a) = if E a then 1 else 0 := by
    unfold eventProb
    by_cases ha : E a
    · simp only [ha,ite_true,sum_tupleLikelihood,hp.2,one_pow]
    · simp [ha]
  simp_rw [he] at h
  rw [h]
  unfold eventProb
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : E r <;> simp [hr]

open SourceFaithfulIs ResearchQuestions FiniteReadRecoveryGenome
open CleanPairObservation CleanNearPair

/-- The concrete first q disjoint pairs of a longer first block,
with the unused trailing reads marginalized exactly. -/
theorem prefix_pair_failure (S : DNAGenome) (L q m : ℕ)
    (hL : L<S.len) (hnear : 2*S.len≤3*L)
    (t : ℝ) (hq : 3*t≤q) (E : (Fin q → DNARead L × DNARead L) → Prop)
    (hE : ∀ a : Fin q → Fin S.len × Fin S.len,
      E (fun i => observePair S L (a i)) →
      ∀ i, ¬ coversNear S.len_pos L (a i).1 (a i).2) :
    eventProb (circularReadPMF S L) (q*2+m)
      (fun r => E (pairs (fun i => r (Fin.castAdd m i)))) ≤ Real.exp (-t) := by
  classical
  let p := circularReadPMF S L
  rw [prefix_event p (circularReadPMF_isPmf S L) (q*2) m (fun r => E (pairs r))]
  rw [pairs_event]
  exact observed_pair_failure S L q hL hnear t hq E hE

#print axioms prefix_pair_failure
#print axioms pairs_weight
#print axioms pairs_event
#print axioms prefix_event
end AssemblyP1.CleanPairFlatten
