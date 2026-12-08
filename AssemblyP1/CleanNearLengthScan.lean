import AssemblyP1.CleanNearEvaluation
import AssemblyP1.CleanPlacementScan
import AssemblyP1.CleanGuardedLengthScan
import AssemblyP1.CleanCanonicalRepresentatives

/-! Concrete near placement enumeration and streaming score maximization.
The only outstanding primitive is the candidate-local index constructor,
including representative IDs. Its semantic contract is explicit. -/
namespace AssemblyP1.CleanNearLengthScan
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanFixedTrie CleanReadDictionary CleanCircularMatcher CleanDictionaryMatcher
open CleanCandidateLocalScore CleanCandidateFilter CleanNearEvaluation
open CleanNearEnumerator CleanPlacementScan CleanNearGuarded CleanPairFlatten CleanLinearRuntime
open CleanStreamSelection CleanCappedScore CleanObservedIndex CleanCertifiedScore

structure LocalIndex (D : DNAGenome) where
  capacity : ℕ
  ids : Fin D.len → Fin capacity
  representatives : List ℕ

abbrev Indexer := (L : ℕ) → (D : DNAGenome) → LocalIndex D

def IndexValid (L : ℕ) (D : DNAGenome) (I : LocalIndex D) : Prop :=
  IndexCorrect D L I.capacity I.ids ∧
  ∀ i,i∈I.representatives ↔ ∃ r : Fin D.len,(I.ids r).val=i ∧
    D.window L r∈CleanCanonicalRepresentatives.family L (supportEdges D L)

def nearList (L n t : ℕ) (x : Fin (n/3) → DNARead L) : List DNAGenome :=
  if h : nearQ t*2≤n/3 then
    let rs := pairs (fun i => x (Fin.castLE h i))
    (List.ofFn rs).flatMap (fun p =>
      (nearCandidatesScan L (nearRmax L n t) p.1 p.2).filterMap asGenome)
  else []

theorem nearList_mem (L n t : ℕ) (x : Fin (n/3) → DNARead L) (D : DNAGenome) :
    D∈nearList L n t x ↔ D∈CleanNearGuarded.guarded L n t x := by
  classical
  unfold nearList CleanNearGuarded.guarded
  simp only [nearCandidatesScan_eq]
  split_ifs with h
  · rw [List.mem_flatMap]
    unfold candidates
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨p,hp,hD⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr hD⟩
    · rintro ⟨i,_,hD⟩
      exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_toFinset.mp hD⟩
  · simp

theorem nearList_cap (L n t : ℕ) (x : Fin (n/3) → DNARead L) (D : DNAGenome)
    (hD : D∈nearList L n t x) :
    D.len ≤ L+nearRmax L n t := by
  have h := (nearList_mem L n t x D).mp hD
  unfold CleanNearGuarded.guarded at h
  split_ifs at h with hg
  · exact candidates_cap _ _ _ _ D h
  · exact False.elim (Finset.notMem_empty _ h)

def candidateScore (index : Indexer) (m : Matcher) (aid n L : ℕ)
    (logs : ℕ → ℕ) (D : DNAGenome) : Option ℤ :=
  let I := index L D
  evaluate m aid n L D I.capacity I.ids I.representatives logs

def run (index : Indexer) (L n t : ℕ) (x : Fin (n/3) → DNARead L)
    (m : Matcher) (aid : ℕ) (logs : ℕ → ℕ) : Option (DNAGenome × ℤ) :=
  scan (candidateScore index m aid n L logs) (nearList L n t x)

open scoped Classical in
theorem score_spec (index : Indexer) (L n t cap : ℕ)
    (hL : 0 < L) (hn : 0 < n/3) (hcap : L+nearRmax L n t≤cap)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (e : Entry)
    (he : lookup (build (sampleRecords x y z)).root (readWord (x ⟨0,hn⟩))=some e)
    (D : DNAGenome) (hD : D∈nearList L n t x)
    (hi : IndexValid L D (index L D)) :
    candidateScore index (fromDictionary (build (sampleRecords x y z))) e.id n L
      (tableLookup n L cap) D =
    if keep L (CleanCanonicalRepresentatives.family L) (fun w => EmpiricalDivergence.freq w (n/3) y)
          (x ⟨0,hn⟩) D ∧ tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
    then some (intScore L n D z) else none := by
  classical
  unfold candidateScore
  dsimp only
  have hfreq : (fun w : DNARead L => EmpiricalDivergence.freq w (n/3) y) =
      (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ)) := by
    funext w
    unfold EmpiricalDivergence.freq EmpiricalDivergence.hits CleanHistogramScore.multiplicity
    congr 1
    congr 1
    congr 1
    ext i
    simp
  rw [hfreq]
  exact evaluate_spec D L (index L D).capacity n cap hL hn
    ((nearList_cap L n t x D hD).trans hcap) (index L D).ids hi.1 x y z e he
    (CleanCanonicalRepresentatives.family L) (CleanCanonicalRepresentatives.family_sub L _)
    (index L D).representatives hi.2

open scoped Classical in
theorem run_spec (index : Indexer) (L n t cap : ℕ)
    (hL : 0 < L) (hn : 0 < n/3) (hcap : L+nearRmax L n t≤cap)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (e : Entry)
    (he : lookup (build (sampleRecords x y z)).root (readWord (x ⟨0,hn⟩))=some e)
    (hi : ∀ D∈nearList L n t x,IndexValid L D (index L D)) :
    let eligible := fun D =>
      D∈CleanNearGuarded.guarded L n t x ∧
      keep L (CleanCanonicalRepresentatives.family L) (fun w => EmpiricalDivergence.freq w (n/3) y)
        (x ⟨0,hn⟩) D ∧ tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
    (match run index L n t x (fromDictionary (build (sampleRecords x y z))) e.id (tableLookup n L cap) with
    | none => ∀ D,¬eligible D
    | some (D,s) => eligible D ∧ intScore L n D z = s ∧
      ∀ T,eligible T → intScore L n T z ≤ s) := by
  classical
  dsimp only
  unfold run
  let score := candidateScore index (fromDictionary (build (sampleRecords x y z))) e.id n L (tableLookup n L cap)
  let ds := nearList L n t x
  have hscore (D : DNAGenome) (hD : D∈ds) :=
    score_spec index L n t cap hL hn hcap x y z e he D hD (hi D hD)
  have hv := scan_valid score ds
  let eligible := fun D : DNAGenome =>
    D∈CleanNearGuarded.guarded L n t x ∧
    keep L (CleanCanonicalRepresentatives.family L) (fun w => EmpiricalDivergence.freq w (n/3) y)
      (x ⟨0,hn⟩) D ∧ tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
  change (match scan score ds with
    | none => ∀ D,¬eligible D
    | some (D,s) => eligible D ∧ intScore L n D z = s ∧
      ∀ T,eligible T → intScore L n T z ≤ s)
  cases hs : scan score ds with
  | none =>
    rw [hs] at hv
    intro D hD
    have hm := (nearList_mem L n t x D).mpr hD.1
    have heq := hv D hm
    change candidateScore index (fromDictionary (build (sampleRecords x y z))) e.id n L (tableLookup n L cap) D=none at heq
    rw [hscore D hm,ite_eq_left hD.2] at heq
    contradiction
  | some p =>
    obtain ⟨D,s⟩ := p
    rw [hs] at hv
    obtain ⟨hm,heq,hmax⟩ := hv
    change candidateScore index (fromDictionary (build (sampleRecords x y z))) e.id n L (tableLookup n L cap) D=some s at heq
    rw [hscore D hm] at heq
    split_ifs at heq with hk
    refine ⟨⟨(nearList_mem L n t x D).mp hm,hk⟩,Option.some.inj heq,?_⟩
    intro T hT
    have ht := (nearList_mem L n t x T).mpr hT.1
    apply hmax T ht
    change candidateScore index (fromDictionary (build (sampleRecords x y z))) e.id n L (tableLookup n L cap) T=some (intScore L n T z)
    rw [hscore T ht,ite_eq_left hT.2]

#print axioms nearList_mem
#print axioms nearList_cap
#print axioms score_spec
#print axioms run_spec
end AssemblyP1.CleanNearLengthScan
