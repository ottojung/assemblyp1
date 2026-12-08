import AssemblyP1.CleanTrainingBudget
import AssemblyP1.CleanShortcut

/-! Pay the elementary generator and shortcut tails using the same
confidence parameter as the selection and concentration bounds. -/
namespace AssemblyP1.CleanGeneratorBudget
open Finset FiniteReadRecovery FiniteReadRecoveryGenome
open SourceFaithfulIs ResearchQuestions ExactReadLikelihood CleanAllLengthsStructure
open CleanGenomeSelection CleanGenomeSeparation CleanConfidenceBudget
open CleanPairProbability CleanNearPair CleanSupportCoverage
open scoped Classical BigOperators

theorem near_pair_budget (G L q : ℕ) (hL : L<G) (hnear : 2*G≤3*L)
    (t : ℝ) (hq : 3*t≤q) :
    eventProb (pairLaw G) q (fun r => ∀ i,
      ¬ coversNear (by omega : 0<G) L (r i).1 (r i).2) ≤ Real.exp (-t) := by
  classical
  calc
    _ ≤ (2/3:ℝ)^q := no_cover_pair_bound G L q hL hnear
    _ ≤ (Real.exp (-(1/3:ℝ)))^q := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (-(1/3:ℝ))]) q
    _ = Real.exp (-(q:ℝ)/3) := by rw [←Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem shortcut_budget (S : DNAGenome) (L m : ℕ)
    (hL : 0<L) (hLG : L<S.len) (hp : PopulationReduction.IsPrimitive S.sym)
    (t : ℝ) (hm : (S.len:ℝ)*t≤ m) :
    eventProb (circularReadPMF S L) (1+m)
      (fun r => ∀ i : Fin m, PopulationReduction.RotEquiv hL
        (r (Fin.natAdd 1 i)) (r (Fin.castAdd m 0))) ≤ Real.exp (-t) := by
  have hg : (0:ℝ)<S.len := by exact_mod_cast S.len_pos
  have hg1 : (1:ℝ)≤S.len := by exact_mod_cast S.len_pos
  have hb : 0≤1-1/(S.len:ℝ) := by
    have h := (div_le_iff₀ hg).mpr (show (1:ℝ)≤1*S.len by simpa using hg1)
    linarith
  calc
    _ ≤ (1-1/(S.len:ℝ))^m := CleanShortcut.rotation_shortcut_tail S L m hL hLG hp
    _ ≤ (Real.exp (-(1/(S.len:ℝ))))^m := pow_le_pow_left₀ hb
      (by linarith [Real.add_one_le_exp (-(1/(S.len:ℝ)))]) m
    _ = Real.exp (-(m:ℝ)/(S.len:ℝ)) := by rw [←Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have h := (le_div_iff₀ hg).mpr (show t*(S.len:ℝ)≤ m by simpa [mul_comm] using hm)
      rw [neg_div]
      exact neg_le_neg h)

#print axioms near_pair_budget
#print axioms shortcut_budget
end AssemblyP1.CleanGeneratorBudget
