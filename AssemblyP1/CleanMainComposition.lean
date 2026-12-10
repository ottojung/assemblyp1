import AssemblyP1.CleanDeferredWinner
import AssemblyP1.CleanExecutableShortcut

/-! Executable main-branch composition. Only three data-structure
primitives remain parameters: candidate-local indexing, observed-support
preprocessing, and final Euler realization. Their semantic contracts
are separate from any work bound. -/
namespace AssemblyP1.CleanMainComposition
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome PopulationReduction OrientedRigidity
open CleanAllLengthsStructure CleanFixedTrie CleanReadDictionary CleanCircularMatcher
open CleanDictionaryMatcher CleanObservedIndex CleanObservedGraph CleanVertexIndex
open CleanLargeScore CleanLargeCountVector CleanLargeGenerator CleanLargeGuarded
open CleanNearLengthScan CleanSharedLogScan CleanCappedScore CleanLargeScanSpec
open CleanCandidateKeys CleanCandidateFilter CleanCandidateKeyTransfer
open CleanExecutableContract CleanKeySaturation CleanCertifiedScore
open EmpiricalDivergence CleanIntegerArithmetic

structure LargeInfo (L K : ℕ) where
  accepted : Bool
  observed : Arc L K → ℕ
  isRep : Arc L K → Bool

abbrev GraphPrep := (L K : ℕ) → List (Arc L K) → LargeInfo L K
abbrev Realizer := (L K h : ℕ) → Weighted L K → DNAGenome

open scoped Classical in
def GraphValid (prep : GraphPrep) : Prop :=
  ∀ L n (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L),
    2≤ L → 0< n/3 →
    let E := observedSupport L (n/3) x
    let es := source x y z
    let info := prep L (vertexDictionary es).next (arcList es)
    (info.accepted=true → WeakConn winPrefix winSuffix E) ∧
    (info.accepted≠true → ¬∃ D : DNAGenome,supportEdges D L=E) ∧
    (info.accepted=true → ∀ e∈arcList es,info.isRep e=true ↔ e.word∈R L E) ∧
    (info.accepted=true → ∀ e∈arcList es,info.observed e=
      CleanHistogramScore.multiplicity y (rep L E e.word))

open scoped Classical in
def RealizerValid (spell : Realizer) : Prop :=
  ∀ L (es : List (DNARead L × Entry)) h n
    (observed : Arc L (vertexDictionary es).next → ℕ) (D : DNAGenome),
    2≤ L → (es.map Prod.fst).Nodup → D.len=h →
    (es.map Prod.fst).toFinset=supportEdges D L →
    (∀ e∈arcList es,roundDiv (h*observed e) n=readCount D L e.word) →
    key L (spell L (vertexDictionary es).next h (vector n h (arcList es) observed))=key L D

def prepared (index : Indexer) (spell : Realizer) (L n t : ℕ)
    (x : Fin (n/3) → DNARead L) (d : Dictionary) (es : List (DNARead L × Entry))
    (info : LargeInfo L (vertexDictionary es).next) (anchor : Entry) : DNAGenome :=
  let arcs := arcList es
  let cap := capForLarge n t arcs info.isRep info.accepted
  let logArray := CleanLogArray.build n L (sharedCap L n t cap)
  let logs := fun j : ℕ => logArray[j]!
  let near := CleanNearLengthScan.run index L n t x (fromDictionary d) anchor.id logs
  let large := runPrepared L _ n arcs info.observed info.isRep cap logs
  CleanDeferredWinner.choose (CleanStatisticalTheorem.fallback L)
    (fun h => spell L _ h (vector (n/3) h arcs info.observed)) near large

def main (index : Indexer) (prep : GraphPrep) (spell : Realizer) : MainRule :=
  fun L n t x y z =>
    if ha : 0< n/3 then
      let d := build (sampleRecords x y z)
      let es := edges d x
      let info := prep L (vertexDictionary es).next (arcList es)
      match lookup d.root (readWord (x ⟨0,ha⟩)) with
      | none => CleanStatisticalTheorem.fallback L
      | some anchor => prepared index spell L n t x d es info anchor
    else CleanStatisticalTheorem.fallback L

open scoped Classical in
theorem guarded_support_eq (L n t : ℕ) (x y : Fin (n/3) → DNARead L)
    (D : DNAGenome) (hD : D∈CleanLargeGuarded.guarded L n t (R L) (rep L) x y) :
    supportEdges D L=observedSupport L (n/3) x := by
  classical
  unfold CleanLargeGuarded.guarded at hD
  dsimp only at hD
  split_ifs at hD
  · exact generate_support _ _ _ _ _ _ D hD
  · exact False.elim (Finset.notMem_empty _ hD)

open scoped Classical in
theorem prepared_key (index : Indexer) (spell : Realizer) (hs : RealizerValid spell)
    (L n t : ℕ) (hL : 2≤ L) (ha : 0< n/3)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (anchor : Entry)
    (hanchor : lookup (build (sampleRecords x y z)).root (readWord (x ⟨0,ha⟩))=some anchor)
    (info : LargeInfo L (vertexDictionary (source x y z)).next)
    (hi : ∀ D∈nearList L n t x,IndexValid L D (index L D))
    (hc : info.accepted=true → WeakConn winPrefix winSuffix (observedSupport L (n/3) x))
    (hr : info.accepted≠true → ¬∃ D : DNAGenome,supportEdges D L=observedSupport L (n/3) x)
    (hf : info.accepted=true → ∀ e∈arcList (source x y z),info.isRep e=true ↔
      e.word∈R L (observedSupport L (n/3) x))
    (ho : info.accepted=true → ∀ e∈arcList (source x y z),info.observed e=
      CleanHistogramScore.multiplicity y (rep L (observedSupport L (n/3) x) e.word))
    (T : DNAGenome)
    (hT : T∈retain L (R L) (fun w => freq w (n/3) y) (x ⟨0,ha⟩)
      (CleanNearGuarded.guarded L n t x ∪ CleanLargeGuarded.guarded L n t (R L) (rep L) x y))
    (hp : tupleLikelihood (circularReadPMF T L) (n-2*(n/3)) z≠0) :
    ∃ D∈retain L (R L) (fun w => freq w (n/3) y) (x ⟨0,ha⟩)
      (CleanNearGuarded.guarded L n t x ∪ CleanLargeGuarded.guarded L n t (R L) (rep L) x y),
      key L (prepared index spell L n t x (build (sampleRecords x y z)) (source x y z) info anchor)=key L D ∧
      tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0 ∧
      intScore L n T z≤ intScore L n D z := by
  classical
  let es := source x y z
  let arcs := arcList es
  let cap := capForLarge n t arcs info.isRep info.accepted
  let logCap := sharedCap L n t cap
  let logs := tableLookup n L logCap
  let near := CleanNearLengthScan.run index L n t x (fromDictionary (build (sampleRecords x y z))) anchor.id logs
  let large := runPrepared L _ n arcs info.observed info.isRep cap logs
  let realize := fun h => spell L _ h (vector (n/3) h arcs info.observed)
  let N := fun D => D∈CleanNearGuarded.guarded L n t x ∧
    keep L (R L) (fun w => freq w (n/3) y) (x ⟨0,ha⟩) D ∧
    tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
  let M := Eligible L n t ha x y z (R L) (rep L)
  have hn' := CleanNearLengthScan.run_spec index L n t logCap (by omega) ha
    (nearCap_le L n t cap) x y z anchor hanchor hi
  have hm' := runAccepted_spec L n t hL ha x y z (R L) (rep L) info.observed info.isRep
    info.accepted hc (fun h => unrealizable_empty L n t _ _ x y (hr h))
    (CleanCanonicalRepresentatives.family_sub L _) hf ho
  have heq : large=runConnected L _ n t arcs info.observed info.isRep info.accepted :=
    prepared_eq L _ n t arcs info.observed info.isRep info.accepted
  rw [←heq] at hm'
  clear heq
  have hnear : match near with
    | none => ∀ D,¬N D
    | some (D,s) => N D ∧ intScore L n D z=s ∧ ∀ T,N T → intScore L n T z≤ s := hn'
  have hlarge : match (generalizing := false) large with
    | none => ∀ D,¬M D
    | some (h,s) => ∃ D,M D ∧ key L (realize h)=key L D ∧ intScore L n D z=s ∧
        ∀ T,M T → intScore L n T z≤ s := by
    revert hm'
    cases large with
    | none =>
      intro hm'
      exact hm'
    | some p =>
      obtain ⟨h,s⟩ := p
      intro hm'
      obtain ⟨D,hD,hlen,hscore,hcounts,hmax⟩ := hm'
      have haccept : info.accepted=true := by
        by_contra h
        have hh := unrealizable_empty L n t (R L) (rep L) x y (hr h)
        exact Finset.notMem_empty _ (hh ▸ hD.1)
      have hE : (es.map Prod.fst).toFinset=observedSupport L (n/3) x :=
        CleanObservedIndex.sample_edges_finset x y z
      have hspec := guarded_support_eq L n t x y D hD.1
      refine ⟨D,hD,?_,hscore,hmax⟩
      apply hs L es h (n/3) info.observed D hL (source_nodup x y z) hlen (hE.trans hspec.symm)
      intro e he
      have hw := count_weight es h (n/3) ha (rep L) (CleanHistogramScore.multiplicity y)
        info.observed (by rw [hE]; exact ho haccept) e he
      rw [hE,←freq_eq y,←hcounts] at hw
      exact hw
  obtain ⟨hmem,hkeep⟩ := Finset.mem_filter.mp hT
  have hT' : N T ∨ M T := (Finset.mem_union.mp hmem).imp (fun h => ⟨h,hkeep,hp⟩)
    (fun h => ⟨h,hkeep,hp⟩)
  obtain ⟨D,hD,hkey,hscore⟩ := CleanDeferredWinner.choose_spec L (fun D => intScore L n D z)
    N M (CleanStatisticalTheorem.fallback L) realize near large hnear hlarge T hT'
  refine ⟨D,?_,hkey,?_,hscore⟩
  · rcases hD with h|h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl h.1),h.2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr h.1),h.2.1⟩
  · exact hD.elim (fun h => h.2.2) (fun h => h.2.2)

theorem main_contract (index : Indexer) (prep : GraphPrep) (spell : Realizer)
    (hi : ∀ L n t (x : Fin (n/3) → DNARead L),2≤ L → 0< n/3 →
      ∀ D∈nearList L n t x,IndexValid L D (index L D))
    (hg : GraphValid prep) (hs : RealizerValid spell) :
    Contract (main index prep spell) := by
  apply contract_of_key
  intro L n t ha hL x y T hT z hp
  obtain ⟨e,he⟩ := first_present x y z ⟨0,ha⟩
  have ⟨hc,hr,hf,ho⟩ := hg L n x y z hL ha
  unfold main
  rw [dite_eq_left ha]
  dsimp only
  rw [he]
  exact prepared_key index spell hs L n t hL ha x y z e he
    (prep L (vertexDictionary (source x y z)).next (arcList (source x y z)))
    (hi L n t x hL ha) hc hr hf ho T hT hp

#print axioms prepared_key
#print axioms main_contract
end AssemblyP1.CleanMainComposition
