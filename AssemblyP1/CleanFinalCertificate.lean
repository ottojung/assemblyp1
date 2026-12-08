import AssemblyP1.CleanCorrectedCharge

/-! Joint statistical and source-level cost certificate for the explicit
array API. B and the unrestricted comparator occur only in the theorem,
not in the executable function. No claim about compiled Lean timing. -/
set_option autoImplicit false
namespace AssemblyP1.CleanFinalCertificate
open SourceFaithfulIs ResearchQuestions
open CleanExplicitOutput CleanConcreteComposition CleanChargedExecution
open CleanCorrectedCharge CleanMinimaxDefinition CleanMinimaxResult
open CleanBoundaryL CleanBinaryInput CleanFullEstimator CleanLinearRuntime
open FiniteReadRecovery FiniteReadRecoveryGenome

/-- Read the returned array as a genome. This is a constant-time
descriptor (a shared array plus its size), not another reconstruction. -/
def decodeOutput (L : ℕ) (a : Array DNA) : DNAGenome :=
  if h : 0<a.size then
    ⟨a.size,h,fun i=>a[i.val]'i.isLt⟩
  else CleanStatisticalTheorem.fallback L

theorem decodeOutput_output {n L : ℕ} (bs : List Bool) (r : Input n L) :
    decodeOutput L (output bs r)=outputGenome bs r := by
  unfold output outputGenome explicitGenome decodeOutput
  dsimp only
  have hp := (concreteClean L n bs (readAt r)).len_pos
  simp only [Array.size_ofFn]
  rw [dite_eq_left hp]
  simp [Array.getElem_ofFn]
  apply Function.hfunext (by simp)
  intro i j hij
  apply heq_of_eq
  apply congrArg (concreteClean L n bs (readAt r)).sym
  apply Fin.ext
  have hv : i.val=j.val := Fin.val_eq_val_of_heq hij
  exact hv

theorem decodeOutput_execute (L n : ℕ) (bs : List Bool) (r : Input n L) :
    decodeOutput L (execute L n bs r).val=outputGenome bs r := by
  rw [execute_val,decodeOutput_output]

open scoped Classical in
/-- The very same deterministic array-returning function is competitive
against the exact finite-output randomized minimax threshold. The source
charge and output-length bounds hold for ALL inputs independently of
the statistical event. -/
theorem certificate (B L n : ℕ) (δ : ℝ) (bs : List Bool)
    (hL : 2≤L) (hLB : L≤B) (hδ0 : 0<δ) (hδ : δ≤1/8)
    (hbits : bitsVal bs=exponent δ)
    (hbs : bs=[] ∨ ∃ rest,bs=true::rest)
    (hn : 10000000000*Nstar B L δ (feasible_exists B L δ hL hδ0 hδ)≤n) :
    (∀ r : Input n L,
      (output bs r).size≤n+L ∧ totalCharge L n bs r≤61488*(n*L+L)) ∧
    ∀ S,InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r=>¬IsRotation (decodeOutput L (output bs (materialize r))) S)≤δ := by
  refine ⟨fun r=>⟨output_size bs r (by omega),totalCharge_linear L n bs r hL hbs⟩,?_⟩
  intro S hS
  simp only [decodeOutput_output]
  exact competitiveOutput B L _ n δ bs hbits hL hLB hδ0 hδ
    (Nstar_feasible B L δ (feasible_exists B L δ hL hδ0 hδ)) hn S hS

#print axioms decodeOutput_output
#print axioms decodeOutput_execute
#print axioms certificate
end AssemblyP1.CleanFinalCertificate
