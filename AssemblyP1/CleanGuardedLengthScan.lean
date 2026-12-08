import AssemblyP1.CleanCappedScore
import AssemblyP1.CleanNearEnumerator

/-! The actual guarded large scan: use the integer representative minimum
to set a cap, check both guards before building the log array, and stream
scores. Connectivity and representative observations are supplied by the
graph preprocessing; no genome spelling is performed here. -/
namespace AssemblyP1.CleanGuardedLengthScan
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open CleanObservedGraph CleanLargeScore CleanLocalFilter CleanIntegerArithmetic
open CleanCandidateFilter CleanLargeGuarded CleanGuardSuccess CleanLinearRuntime
open CleanLargeLengthSelection CleanCappedScore CleanLogPrecision CleanStreamSelection
open CleanHistogramScore CleanVertexIndex CleanGraphBalance
open CleanFixedTrie CleanNearEnumerator

variable {L K : ℕ}

def repMinimum (es : List (Arc L K)) (isRep : Arc L K → Bool) : ℕ :=
  minimumPairs ((es.filter isRep).map (fun e => (0,e.entry.second)))

def cap? (L n t : ℕ) (es : List (Arc L K)) (isRep : Arc L K → Bool) : Option ℕ :=
  if largeStatGuardB n L t statK then
    let k := repMinimum es isRep
    let h := lengthCap (n/3) k
    if decide (0 < k) && largeWorkGuardB h es.length (Nat.log 2 (n+L+2)+1) n L workK
    then some h else none
  else none

def run (L K n t : ℕ) (es : List (Arc L K)) (observed : Arc L K → ℕ)
    (isRep : Arc L K → Bool) : Option (ℕ × ℤ) :=
  match cap? L n t es isRep with
  | none => none
  | some h =>
    let logArray := CleanLogArray.build n L h
    bestLength L K n h es observed isRep (fun j => logArray[j]!)

theorem scan_congr {X : Type*} (f g : X → Option ℤ) (xs : List X)
    (he : ∀ x∈xs,f x=g x) :
    scan f xs=scan g xs := by
  unfold scan
  suffices ∀ a : Option (X × ℤ),xs.foldl (step f) a=xs.foldl (step g) a by
    exact this none
  induction xs with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    simp only [List.foldl_cons,step,he x List.mem_cons_self]
    exact ih (fun y hy => he y (List.mem_cons_of_mem _ hy)) _

theorem bestLength_capped_eq (L K n h : ℕ) (es : List (Arc L K))
    (observed : Arc L K → ℕ) (isRep : Arc L K → Bool) :
    bestLength L K n h es observed isRep (tableLookup n L h) =
      bestLength L K n h es observed isRep (logTable (n+L)) := by
  unfold bestLength
  apply scan_congr
  intro j hj
  exact lengthScore_capped_eq (by have := List.mem_range.mp hj; omega) es observed isRep

theorem repMinimum_spec {a b c : ℕ} (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (R : Finset (DNARead L))
    (hR : R ⊆ ((source x y z).map Prod.fst).toFinset)
    (isRep : Arc L (vertexDictionary (source x y z)).next → Bool)
    (hr : ∀ e∈arcList (source x y z),isRep e=true ↔ e.word∈R) :
    repMinimum (arcList (source x y z)) isRep =
      minPositiveCount R (CleanHistogramScore.multiplicity y) := by
  classical
  unfold repMinimum
  apply minimumPairs_eq R (fun _ => 0) (CleanHistogramScore.multiplicity y)
  intro p
  rw [List.mem_map]
  constructor
  · rintro ⟨e,he,rfl⟩
    obtain ⟨hm,hb⟩ := List.mem_filter.mp he
    exact ⟨e.word,(hr e hm).mp hb,by rw [(entry_counts x y z e hm).1]⟩
  · rintro ⟨w,hw,rfl⟩
    have hm : w∈(arcList (source x y z)).map Arc.word := by
      rw [arcWords,←List.mem_toFinset]
      exact hR hw
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hm
    refine ⟨e,List.mem_filter.mpr ⟨he,(hr e he).mpr (heq ▸ hw)⟩,?_⟩
    rw [(entry_counts x y z e he).1,heq]

theorem min_freq_all {L : ℕ} (R : Finset (DNARead L)) (c : DNARead L → ℕ)
    (n : ℕ) (hn : 0 < n) :
    minimum R (fun w => (c w:ℝ)/n) = (minPositiveCount R c:ℝ)/n := by
  classical
  by_cases hR : R.Nonempty
  · exact minimum_freq_eq R c n hn hR
  · simp [minimum,minPositiveCount,hR]

theorem cap_eq (L n t : ℕ) (hn : 0 < n/3)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (R : RepFamily L)
    (isRep : Arc L (vertexDictionary (source x y z)).next → Bool)
    (hR : R (observedSupport L (n/3) x) ⊆ observedSupport L (n/3) x)
    (hr : ∀ e∈arcList (source x y z),isRep e=true ↔ e.word∈R (observedSupport L (n/3) x)) :
    let E := observedSupport L (n/3) x
    let f := fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ)
    let h := inferredMax L E R f
    cap? L n t (arcList (source x y z)) isRep =
      @ite _ (largeStatGuard n L t statK ∧ 0 < minimum (R E) f ∧
        largeWorkGuard h E.card (Nat.log 2 (n+L+2)+1) n L workK)
        (Classical.propDecidable _) (some h) none := by
  classical
  dsimp only
  have he : ((source x y z).map Prod.fst).toFinset=observedSupport L (n/3) x := by
    unfold source
    exact CleanObservedIndex.sample_edges_finset x y z
  have hmin := repMinimum_spec x y z (R (observedSupport L (n/3) x)) (by rw [he]; exact hR) isRep hr
  have hcard : (arcList (source x y z)).length=(observedSupport L (n/3) x).card := by
    rw [arcList_length,←he,List.toFinset_card_of_nodup (source_nodup x y z),List.length_map]
  unfold cap?
  dsimp only
  rw [hmin,hcard]
  have hstat := largeStatGuardB_eq_true_iff n L t statK
  by_cases hs : largeStatGuard n L t statK
  · rw [ite_eq_left (hstat.mpr hs)]
    rw [min_freq_all _ _ _ hn]
    by_cases hk : 0 < minPositiveCount (R (observedSupport L (n/3) x)) (CleanHistogramScore.multiplicity y)
    · have hc : inferredMax L (observedSupport L (n/3) x) R
          (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ)) =
          lengthCap (n/3) (minPositiveCount (R (observedSupport L (n/3) x)) (CleanHistogramScore.multiplicity y)) := by
        unfold inferredMax
        rw [min_freq_all _ _ _ hn]
        exact (lengthCap_eq_floor _ _ hn hk).symm
      rw [hc]
      have hkR : 0 < (minPositiveCount (R (observedSupport L (n/3) x)) (CleanHistogramScore.multiplicity y):ℝ)/(n/3 : ℕ) := by
        positivity
      simp only [hs,hk,hkR,decide_true,Bool.true_and,true_and]
      by_cases hw : largeWorkGuard (lengthCap (n/3) (minPositiveCount (R (observedSupport L (n/3) x)) (CleanHistogramScore.multiplicity y)))
          (observedSupport L (n/3) x).card (Nat.log 2 (n+L+2)+1) n L workK
      · rw [ite_eq_left ((largeWorkGuardB_eq_true_iff ..).mpr hw),ite_eq_left hw]
      · rw [ite_eq_right (fun hb => hw ((largeWorkGuardB_eq_true_iff ..).mp hb)),ite_eq_right hw]
    · have hz : minPositiveCount (R (observedSupport L (n/3) x)) (CleanHistogramScore.multiplicity y)=0 := by omega
      simp [hz]
  · rw [ite_eq_right (fun hb => hs (hstat.mp hb))]
    simp [hs]

#print axioms bestLength_capped_eq
#print axioms cap_eq
end AssemblyP1.CleanGuardedLengthScan
