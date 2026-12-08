import AssemblyP1.CleanActualScanBounds

/-! The runtime consumes a binary confidence exponent, not a real number.
Decode only after the full-length shortcut, and stop after detecting s>n.
This wrapper is equal to the existing numerical-exponent rule on every
input, even if the binary encoding is much longer than the reads. -/
namespace AssemblyP1.CleanBinaryInput
open SourceFaithfulIs ResearchQuestions CleanExecutableContract
open CleanExecutableShortcut CleanLinearRuntime CleanFullEstimator
open CleanMinimaxDefinition CleanWorkAccounting

def baseBits (A : MainRule) (L n : ℕ) (bs : List Bool)
    (r : Fin n → DNARead L) : DNAGenome :=
  baseRuleExec A L n (decodeCapped n bs).1 r

theorem baseBits_eq (A : MainRule) (L n : ℕ) (bs : List Bool)
    (r : Fin n → DNARead L) : baseBits A L n bs r = baseRuleExec A L n (bitsVal bs) r := by
  unfold baseBits
  by_cases hs : bitsVal bs≤ n
  · rw [decodeCapped_value_of_le hs]
  · rw [decodeCapped_value_of_gt (by omega : n< bitsVal bs)]
    unfold baseRuleExec
    rw [ite_eq_right (by omega : ¬MainGuard L n (n+1))]
    rw [ite_eq_right (by omega : ¬MainGuard L n (bitsVal bs))]

def completeBits (A : MainRule) (L n : ℕ) (bs : List Bool)
    (r : Fin n → DNARead L) : DNAGenome :=
  if hL : 0< L then
    if hn : 0< n then
      CleanACRotation.compose hL (n-1) (baseBits A L (1+(n-1)) bs)
        (resize (by omega : 1+(n-1)=n) r)
    else CleanStatisticalTheorem.fallback L
  else CleanStatisticalTheorem.fallback L

theorem completeBits_eq (A : MainRule) (L n : ℕ) (bs : List Bool)
    (r : Fin n → DNARead L) : completeBits A L n bs r = completeRuleAC A L n (bitsVal bs) r := by
  unfold completeBits completeRuleAC
  split_ifs
  · have he : baseBits A L (1+(n-1)) bs = baseRuleExec A L (1+(n-1)) (bitsVal bs) := by
      funext x
      exact baseBits_eq A L _ bs x
    rw [he]
  · rfl
  · rfl

open FiniteReadRecovery FiniteReadRecoveryGenome CleanBoundaryL

open scoped Classical in
theorem competitive_bits (A : MainRule) (hA : Contract A)
    (B L m n : ℕ) (δ : ℝ) (bs : List Bool) (hbits : bitsVal bs=exponent δ)
    (hL : 2≤ L) (hLB : L≤ B) (hδ0 : 0<δ) (hδ : δ≤ 1/8)
    (hm : Feasible B L m δ) (hn : 10000000000*m≤ n) :
    ∀ S,InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (completeBits A L n bs r) S)≤δ := by
  intro S hS
  simpa only [completeBits_eq,hbits] using competitive_ruleAC A hA B L m n δ hL hLB hδ0 hδ hm hn S hS

theorem confidence_reads_le (n : ℕ) (hn : 0< n) (bs : List Bool)
    (hbs : bs=[] ∨ ∃ rest,bs=true::rest) :
    (decodeCapped n bs).2≤ n+2 := capped_decode_linear n hn bs hbs

open CleanMainComposition CleanNearLengthScan

open scoped Classical in
/-- End-to-end statistical theorem for the actual composed rule. The
three outstanding primitive contracts are visible in the statement;
there is no assumption about the estimator's candidate set or score
maximization left over. This is not yet a runtime theorem. -/
theorem competitive_composed (index : Indexer) (prep : GraphPrep) (spell : Realizer)
    (hi : ∀ L n t (x : Fin (n/3) → DNARead L),2≤ L → 0< n/3 →
      ∀ D∈nearList L n t x,IndexValid L D (index L D))
    (hg : GraphValid prep) (hs : RealizerValid spell)
    (B L m n : ℕ) (δ : ℝ) (bs : List Bool) (hbits : bitsVal bs=exponent δ)
    (hL : 2≤ L) (hLB : L≤ B) (hδ0 : 0<δ) (hδ : δ≤ 1/8)
    (hm : Feasible B L m δ) (hn : 10000000000*m≤ n) :
    ∀ S,InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (completeBits (main index prep spell) L n bs r) S)≤δ :=
  competitive_bits _ (main_contract index prep spell hi hg hs) B L m n δ bs hbits hL hLB hδ0 hδ hm hn

#print axioms competitive_composed
#print axioms baseBits_eq
#print axioms completeBits_eq
#print axioms competitive_bits
#print axioms confidence_reads_le
end AssemblyP1.CleanBinaryInput
