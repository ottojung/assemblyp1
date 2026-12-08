import AssemblyP1.CleanExecutableContract
import AssemblyP1.CleanACRotation

/-! Replacement of the mathematical rotation test by the executable
single-pattern AC scan. The main branch remains a parameter. -/
namespace AssemblyP1.CleanExecutableShortcut
open SourceFaithfulIs ResearchQuestions CleanExecutableContract
open CleanTripleSplit CleanFullEstimator

def baseRuleExec (A : MainRule) (L n s : ℕ) (r : Fin n → DNARead L) : DNAGenome :=
  if MainGuard L n s then
    runMain A L n (s+4) (resize (splitLen_eq n) r)
  else CleanStatisticalTheorem.fallback L

theorem baseRuleExec_eq (A : MainRule) (L n s : ℕ) (r : Fin n → DNARead L) :
    baseRuleExec A L n s r = baseRule A L n s r := by
  unfold baseRuleExec baseRule
  split_ifs <;> rfl

def completeRuleAC (A : MainRule) (L n s : ℕ)
    (r : Fin n → DNARead L) : DNAGenome :=
  if hL : 0<L then
    if hn : 0<n then
      CleanACRotation.compose hL (n-1) (baseRuleExec A L (1+(n-1)) s)
        (resize (by omega : 1+(n-1)=n) r)
    else CleanStatisticalTheorem.fallback L
  else CleanStatisticalTheorem.fallback L

theorem completeRuleAC_eq (A : MainRule) (L n s : ℕ)
    (r : Fin n → DNARead L) :
    completeRuleAC A L n s r = completeRule A L n s r := by
  unfold completeRuleAC completeRule
  split_ifs
  · have he : baseRuleExec A L (1+(n-1)) s = baseRule A L (1+(n-1)) s := by
      funext x
      exact baseRuleExec_eq A L _ s x
    rw [he]
    apply CleanACRotation.compose_eq
  · rfl
  · rfl

open FiniteReadRecovery FiniteReadRecoveryGenome CleanMinimaxDefinition CleanBoundaryL

open scoped Classical in
/-- Statistical competitiveness transfers to the executable outer wrapper,
provided its main branch satisfies the existing candidate contract. -/
theorem competitive_ruleAC (A : MainRule) (hA : Contract A)
    (B L m n : ℕ) (δ : ℝ) (hL : 2≤L) (hLB : L≤B)
    (hδ0 : 0 < δ) (hδ : δ≤1/8) (hm : Feasible B L m δ)
    (hn : 10000000000*m≤n) :
    ∀ S, InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (completeRuleAC A L n (exponent δ) r) S)≤δ := by
  intro S hS
  simpa only [completeRuleAC_eq] using competitive_rule A hA B L m n δ hL hLB hδ0 hδ hm hn S hS

#print axioms baseRuleExec_eq
#print axioms completeRuleAC_eq
#print axioms competitive_ruleAC
end AssemblyP1.CleanExecutableShortcut
