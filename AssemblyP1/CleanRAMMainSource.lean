import AssemblyP1.CleanRAMMainNear

/-! Equality with the concrete guarded source rule, including the
rejected graph case where the source discards its graph payload. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMMainSource
open ResearchQuestions CleanExplicitOutput CleanRAMMainPrepared CleanRAMMainNear
open CleanRAMSampleGraphBounds CleanConcreteComposition CleanRealizableGuard
open CleanGraphPayload CleanObservedGraph CleanVertexIndex CleanFixedTrie
open CleanNearLengthScan CleanCappedScore CleanSharedLogScan CleanLargeCountVector
open CleanWeightedRealizer CleanMainComposition CleanCircularMatcher
variable {n L : ℕ}

def spellAt (r : Input n L) (h : ℕ) : DNAGenome :=
  realize L (vertexDictionary (es r)).next h (vector (n/3) h (arcList (es r)) (inf r).observed)

def largeResult (r : Input n L) (t : ℕ) : Option (ℕ×ℤ) :=
  runPrepared L (vertexDictionary (es r)).next n (arcs r).toList
    (inf r).observed (inf r).isRep (largeCap r t) (tableLookup n L (cap r t))

set_option maxHeartbeats 1500000 in
theorem prepared_eq_source (r : Input n L) (t : ℕ) (anchor : Entry) :
    prepared (CleanNearIndex.indexer minStart) realize L n t (first r) (dict r) (es r)
      (guarded graphPrep L (vertexDictionary (es r)).next (arcList (es r))) anchor =
    CleanDeferredWinner.choose (CleanStatisticalTheorem.fallback L) (spellAt r)
      (nearResult r t anchor.id) (largeResult r t) := by
  have hinfo : graphPrep L (vertexDictionary (es r)).next (arcList (es r))=inf r := rfl
  have htrue : (inf r).accepted=true := rfl
  have harcs : (arcs r).toList=arcList (es r) := by simp [arcs,arcArray]
  have hg : guarded graphPrep L (vertexDictionary (es r)).next (arcList (es r)) =
      (if accepted r then inf r else ⟨false,fun _=>0,fun _=>false⟩) := by
    unfold guarded
    change (if accepted r then graphPrep L _ _ else _) = _
    rw [hinfo]
    rfl
  rw [hg]
  by_cases ha : accepted r=true
  · rw [ite_eq_left ha]
    unfold prepared nearResult largeResult spellAt cap largeCap
    rw [harcs,htrue,ha]
    rfl
  · have hf : accepted r=false := Bool.eq_false_iff.mpr ha
    rw [ite_eq_right ha]
    unfold prepared nearResult largeResult cap largeCap
    simp only [hf,capForLarge,Bool.false_eq_true,ite_false,runPrepared]
    change CleanDeferredWinner.choose _ _ (CleanNearLengthScan.run (CleanNearIndex.indexer minStart) L n t (first r)
      (CleanDictionaryMatcher.fromDictionary (dict r)) anchor.id (tableLookup n L (sharedCap L n t none))) none =
      CleanDeferredWinner.choose _ _ _ none
    cases CleanNearLengthScan.run (CleanNearIndex.indexer minStart) L n t (first r)
      (CleanDictionaryMatcher.fromDictionary (dict r)) anchor.id (tableLookup n L (sharedCap L n t none)) <;> rfl

theorem main_eq_source (r : Input n L) (t : ℕ) (anchor : Entry) (ha : 0<n/3)
    (hanchor : lookup (dict r).root (readWord (first r ⟨0,ha⟩))=some anchor) :
    main (CleanNearIndex.indexer minStart) (guarded graphPrep) realize L n t
      (first r) (second r) (third r) =
    CleanDeferredWinner.choose (CleanStatisticalTheorem.fallback L) (spellAt r)
      (nearResult r t anchor.id) (largeResult r t) := by
  unfold main
  rw [dite_eq_left ha]
  change (match lookup (dict r).root (readWord (first r ⟨0,ha⟩)) with
    | none => CleanStatisticalTheorem.fallback L
    | some a => prepared _ _ L n t (first r) (dict r) (es r)
        (guarded graphPrep L (vertexDictionary (es r)).next (arcList (es r))) a) = _
  rw [hanchor]
  exact prepared_eq_source r t anchor

#print axioms main_eq_source
end AssemblyP1.CleanRAMMainSource
