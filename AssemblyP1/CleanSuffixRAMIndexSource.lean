import AssemblyP1.CleanSuffixRAMCircularIndex
import AssemblyP1.CleanNearIndex
import AssemblyP1.CleanSuffixRedirectMembership

/-! Connect the produced ID arrays to the existing candidate indexer;
representative selection is the remaining operational stage. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMIndexSource
open ResearchQuestions SourceFaithfulIs CleanCircularMatcher
open CleanSuffixArrayBuild CleanSuffixLiveIndex CleanNearIndex
open CleanCandidateLocalScore

theorem edge_source (start : MinStart) (L : ℕ) (D : DNAGenome) :
    let xs := circularText D L
    let : NeZero (2*xs.length+1) := ⟨by omega⟩
    let b := build xs
    let hb := (build_valid xs).1
    (indexer start L D).capacity=b.live ∧
      ∀ r : Fin D.len, ((indexer start L D).ids r).val=(positions b hb L D.len r).val := by
  exact ⟨rfl,fun _=>rfl⟩

theorem cost_linear (G L M k : ℕ) (hL : 1≤L) (hLG : L≤G)
    (hM : M=G+L-1) (hk : k≤1159*M+515) : k≤2318*G+515 := by omega

#print axioms edge_source
#print axioms cost_linear
end AssemblyP1.CleanSuffixRAMIndexSource
