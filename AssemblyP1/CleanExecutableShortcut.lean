import AssemblyP1.CleanExecutableContract
import AssemblyP1.CleanACRotation

/-! Replacement of the mathematical rotation test by the executable
single-pattern AC scan. The main branch remains a parameter. -/
namespace AssemblyP1.CleanExecutableShortcut
open SourceFaithfulIs ResearchQuestions CleanExecutableContract
open CleanTripleSplit CleanFullEstimator

noncomputable def completeRuleAC (A : MainRule) (L n s : ℕ)
    (r : Fin n → DNARead L) : DNAGenome :=
  if hL : 0<L then
    if hn : 0<n then
      CleanACRotation.compose hL (n-1) (baseRule A L (1+(n-1)) s)
        (resize (by omega : 1+(n-1)=n) r)
    else CleanStatisticalTheorem.fallback L
  else CleanStatisticalTheorem.fallback L

theorem completeRuleAC_eq (A : MainRule) (L n s : ℕ)
    (r : Fin n → DNARead L) :
    completeRuleAC A L n s r = completeRule A L n s r := by
  unfold completeRuleAC completeRule
  split_ifs
  · apply CleanACRotation.compose_eq
  · rfl
  · rfl

#print axioms completeRuleAC_eq
end AssemblyP1.CleanExecutableShortcut
