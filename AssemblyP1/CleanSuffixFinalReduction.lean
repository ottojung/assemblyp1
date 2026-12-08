import AssemblyP1.CleanSuffixMissingMembership
import AssemblyP1.CleanConcreteComposition
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixFinalReduction
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayBuild
open CleanSuffixStepFrame CleanSuffixActualFrame CleanSuffixPrefix
open CleanSuffixEndpos CleanSuffixClassSplit CleanSuffixStrongInvariant
open CleanSuffixWholeInduction CleanSuffixActualRows CleanSuffixMissingMembership
open CleanSuffixAppendCompose CleanSuffixTransitionLayout CleanSuffixLiveIndex
open CleanSuffixLinkThreshold CleanNearIndex
variable {N : ℕ} [NeZero N]
/-- The one remaining suffix correctness condition, restricted to an actual
clone case with the strong invariant already established before the append. -/
def CloneTraceCorrect (N : ℕ) [NeZero N] : Prop :=
  ∀ (b : Build N) (hb : Valid b) (c : Fin 4) (hcap : b.live+2≤N)
    (xs z : Word) (ls : Fin b.live → Word) (q : Fin b.live) (on : Bool),
    LastStored b → StrongInv b hb xs ls →
    CaseInfo b hb c hcap xs z ls q on → on=true → RedirectExact b hb c hcap q
theorem layouts_of_clone (hc : CloneTraceCorrect N) : StepLayouts N := by
  intro b hb xs ls c hl hs hcap
  obtain ⟨z,q,on,C⟩ := actual_case b hb c hcap xs ls hl hs
  refine ⟨z,q,appendLabels b c ls xs z,cloneOpt b c hb q z on C.frame,
    C.repeated,C.rep,?_,?_⟩
  · exact layout_of_frame b c hb hcap xs z ls q on C.frame hs.1 C.split_len C.direct_label
  · exact actual_rows b hb c hcap C hl hs
      (missing_exact b hb c hcap xs ls hs) (hc b hb c hcap xs z ls q on hl hs C)
theorem suffixValid_of_clone (hc : ∀ N [NeZero N], CloneTraceCorrect N) : SuffixValid :=
  suffixValid_of_layouts (fun N => layouts_of_clone (hc N))
theorem writes_of_clone (hc : ∀ N [NeZero N], CloneTraceCorrect N)
    (xs : Word) : (build xs).writes≤3*xs.length+1 :=
  writes_of_layouts (fun N => layouts_of_clone (hc N)) xs
#print axioms layouts_of_clone
#print axioms suffixValid_of_clone
#print axioms writes_of_clone
end AssemblyP1.CleanSuffixFinalReduction
