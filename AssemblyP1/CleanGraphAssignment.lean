import AssemblyP1.CleanGraphPayload

/-! Actual shared-array graph assignment, clean milestone #506.
The reference computations in CleanArrayPropagation are used only in
theorems. All degree, adjacency, seed, and representative arrays are
built once and captured by immutable lookup closures. -/
set_option autoImplicit false
namespace AssemblyP1.CleanGraphAssignment

open SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open CleanObservedGraph CleanArrayPropagation CleanGraphPayload
open CleanSupportRepresentatives CleanCanonicalRepresentatives CleanChainPropagation
open CleanLinearTraversal CleanAllLengthsStructure CleanCircularMatcher
open Finset

variable {L K : ℕ}

/-- Materialize degree arrays once, then compute each junction flag. -/
def sharedJunction (arcs : Array (Arc L K)) : Array Bool :=
  let out := outDegArr arcs
  let inc := inDegArr arcs
  Array.ofFn (fun v : Fin K =>
    decide (out.getD v.val 0 ≠ 1 ∨ inc.getD v.val 0 ≠ 1))

theorem sharedJunction_eq (arcs : Array (Arc L K)) :
    sharedJunction arcs = isJuncArr arcs := rfl

/-- Both edge tables use the same immutable junction array. -/
structure GraphTables (arcs : Array (Arc L K)) where
  seed : Array Bool
  succ : Array (Option (Fin arcs.size))

def sharedTables (arcs : Array (Arc L K)) : GraphTables arcs :=
  let junction := sharedJunction arcs
  let first := firstOutArr arcs
  ⟨Array.ofFn (fun i : Fin arcs.size =>
      junction.getD ((tailAt arcs i).val) false),
    Array.ofFn (fun i : Fin arcs.size =>
      if junction.getD ((headAt arcs i).val) false = false then
        first.getD ((headAt arcs i).val) none else none)⟩

theorem sharedSeed_eq (arcs : Array (Arc L K)) :
    (sharedTables arcs).seed = isSeedArr arcs := rfl

theorem sharedSucc_eq (arcs : Array (Arc L K)) :
    (sharedTables arcs).succ = succArr arcs := rfl

def hasSeed (arcs : Array (Arc L K)) (seed : Array Bool) : Bool :=
  (List.finRange arcs.size).any fun i => seed.getD i.val false

theorem hasSeed_eq (arcs : Array (Arc L K)) :
    hasSeed arcs (sharedTables arcs).seed = anySeedArr arcs := rfl

/-- The assignment is total even on nonrealizable inputs. For a valid
nonempty support, either all arcs get their unique seed, or there is
one canonical lexicographically least fallback. The fallback is scanned
once, only in the no-junction case. -/
def assignment (L K : ℕ) (arcs : Array (Arc L K)) : Assignment arcs :=
  if h : 0<arcs.size then
    let t := sharedTables arcs
    if hasSeed arcs t.seed then
      let reps := (assignReps arcs t.succ t.seed).1
      ⟨fun i => (reps.getD i.val none).getD i,fun i => t.seed.getD i.val false⟩
    else
      let j := fallbackIdx arcs h
      ⟨fun _ => j,fun i => i==j⟩
  else ⟨fun i => i,fun _ => false⟩

/-- Remaining assignment completeness obligation in terms of the
existing concrete traversal. For each seed and each reachable edge,
the shared table stores that seed. This is a property of the actual
markChain/assignReps fold, not an algorithm supplied to the estimator. -/
def AssignmentCoverage : Prop :=
  ∀ L K (arcs : Array (Arc L K)),
    (∀ j₁ j₂ : Fin arcs.size, ∀ n₁ n₂ : ℕ, ∀ i : Fin arcs.size,
      (isSeedArr arcs).getD j₁.val false=true →
      (isSeedArr arcs).getD j₂.val false=true →
      succWalkArr arcs n₁ (some j₁)=some i →
      succWalkArr arcs n₂ (some j₂)=some i →
      j₁=j₂ ∧ n₁=n₂) →
    (∀ j i : Fin arcs.size, ∀ n : ℕ,
      (isSeedArr arcs).getD j.val false=true →
      succWalkArr arcs n (some j)=some i → n<arcs.size) →
    ∀ j i : Fin arcs.size, ∀ n : ℕ,
      (isSeedArr arcs).getD j.val false=true →
      succWalkArr arcs n (some j)=some i →
      (assignReps arcs (succArr arcs) (isSeedArr arcs)).1.getD i.val none=some j

/-- Any forward seed occurrence identifies the canonical representative,
by uniqueness of the segment decomposition. -/
theorem seed_word_eq
    (arcs : Array (Arc L K)) (E : Finset (DNARead L))
    (vdec : Fin K → DNARead (L-1))
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec (arcAt arcs i).tail=winPrefix (arcAt arcs i).word)
    (hhead : ∀ i : Fin arcs.size, vdec (arcAt arcs i).head=winSuffix (arcAt arcs i).word)
    (hvdec : Function.Injective vdec)
    {D : DNAGenome} (hE' : E=supportEdges D L)
    (hJ : supJunctions L E ≠ ∅) (j i : Fin arcs.size) (n : ℕ)
    (hs : (isSeedArr arcs).getD j.val false=true)
    (hw : succWalkArr arcs n (some j)=some i) :
    wordAt arcs j=representative L E (wordAt arcs i) := by
  have hwalk := succWalk_word arcs E vdec hE hnodup htail hhead hvdec n (some j)
  simp only [Option.map_some,Option.bind_some,hw] at hwalk
  have hseed : wordAt arcs j ∈ seedF L E := by
    unfold seedF
    exact Finset.mem_filter.mpr ⟨wordAt_mem arcs E hE j,
      (isSeedArr_iff arcs E vdec hE hnodup htail hhead hvdec j).mp hs⟩
  obtain ⟨p,hp,hpi,hr⟩ := chainRep_spec L E
    (segPt_cover L E hE' hJ (wordAt_mem arcs E hE i))
  obtain ⟨v,k⟩ := p
  have hvs := segSet_fst L E hp
  have hvw := segPt_get_eq L E hp
  rw [hpi] at hvw
  have heq := chain_inj L E hseed hvs hwalk.symm hvw
  rw [←chainRep_eq_representative L E hE' hJ (wordAt_mem arcs E hE i),hr]
  exact heq.2

theorem assignment_valid (hc : AssignmentCoverage) :
    AssignmentValid assignment := by
  intro L K arcs E vdec hE hn ht hh hv hR i
  obtain ⟨D,hD⟩ := hR
  have hE' : E=supportEdges D L := hD.symm
  have hne : 0<arcs.size := Nat.zero_lt_of_lt i.isLt
  have hwE := wordAt_mem arcs E hE i
  have hneE : E.Nonempty := ⟨_,hwE⟩
  have hs := anySeedArr_iff arcs E vdec hE hn ht hh hv
  have htab := sharedSeed_eq arcs
  have hsucc := sharedSucc_eq arcs
  have hany := hasSeed_eq arcs
  unfold assignment
  rw [dite_eq_left hne]
  dsimp only
  by_cases hJ : supJunctions L E = ∅
  · have hfalse : anySeedArr arcs=false := by
      by_contra h
      exact (hs.mp (Bool.eq_true_of_ne_false h)) hJ
    rw [hany,hfalse]
    simp only [Bool.false_eq_true,ite_false]
    have hfb := fallbackIdx_word arcs E hE hne hneE hJ
    constructor
    · unfold representative
      rw [ite_eq_left hJ]
      exact hfb
    · rw [family_empty_junction L E hJ hneE,Finset.mem_singleton]
      simp only [beq_iff_eq]
      rw [←hfb]
      exact ⟨fun h => congrArg (wordAt arcs) h,
        fun h => wordAt_inj arcs E hE hn h⟩
  · have htrue := hs.mpr hJ
    rw [hany,htrue]
    simp only [ite_true]
    rw [htab,hsucc]
    obtain ⟨j,n,hsj,hw⟩ := succWalk_cover arcs E vdec hE hn ht hh hv hE' hJ i
    have hrep := hc L K arcs
      (fun j₁ j₂ n₁ n₂ k h₁ h₂ e₁ e₂ =>
        succWalk_unique arcs E vdec hE hn ht hh hv h₁ h₂ e₁ e₂)
      (fun j k n hj hw => by
        have hjs : wordAt arcs j ∈ seedF L E := Finset.mem_filter.mpr
          ⟨wordAt_mem arcs E hE j,(isSeedArr_iff arcs E vdec hE hn ht hh hv j).mp hj⟩
        exact succWalk_bound arcs E vdec hE hn ht hh hv hjs hw)
      j i n hsj hw
    rw [hrep,Option.getD_some]
    refine ⟨seed_word_eq arcs E vdec hE hn ht hh hv hE' hJ j i n hsj hw,?_⟩
    rw [isSeedArr_iff arcs E vdec hE hn ht hh hv i]
    unfold family
    rw [ite_eq_right hJ,RepFamily_eq_filter L E hJ,Finset.mem_filter]
    exact ⟨fun h => ⟨hwE,h⟩,And.right⟩

#print axioms sharedSeed_eq
#print axioms sharedSucc_eq
#print axioms seed_word_eq
#print axioms assignment_valid
end AssemblyP1.CleanGraphAssignment
