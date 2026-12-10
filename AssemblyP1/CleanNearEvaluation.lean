import AssemblyP1.CleanCappedScore
import AssemblyP1.CleanNearGuarded

/-! The near candidate evaluator takes a shared dictionary matcher and a
local window index. No ambient dictionary scan, word-universe scan, or
per-placement dictionary rebuild is needed. The window-index and
representative-index contracts are explicit in the correctness theorem. -/
namespace AssemblyP1.CleanNearEvaluation
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanFixedTrie CleanReadDictionary CleanCircularMatcher CleanDictionaryMatcher
open CleanCandidateHistogram CleanCandidateLocalScore CleanLocalFilter
open CleanCandidateFilter CleanIntegerFilter CleanSparseCoverageScore
open CleanCappedScore CleanLogPrecision CleanCertifiedScore

def hasAnchor (m : Matcher) (D : DNAGenome) (L aid : ℕ) : Bool :=
  (reportCircular m D L).any (fun p => p.any (fun e => e.id==aid))

theorem hasAnchor_iff (D : DNAGenome) (L : ℕ) (hL : 0 < L)
    (xs : List (Block × List (Fin 4))) (hlen : ∀ x∈xs,x.2.length=L)
    (u : DNARead L) (e : Entry) (hu : lookup (build xs).root (readWord u)=some e) :
    hasAnchor (fromDictionary (build xs)) D L e.id=true ↔ 0 < readCount D L u := by
  classical
  unfold hasAnchor
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,hp,ha⟩
    obtain ⟨i,hi,hget⟩ := List.mem_iff_getElem.mp hp
    let r : Fin D.len := ⟨i,by rw [reportCircular_length _ _ _ hL] at hi; exact hi⟩
    have he := reportCircular_at xs L hL hlen D r
    rw [getElem!_pos _ i hi,hget] at he
    cases p with
    | none => simp at ha
    | some f =>
      have hid : f.id=e.id := by simpa using ha
      have hw := (build_valid xs).2 _ _ _ _ he.symm hu hid
      have hw' := readWord_injective L hw
      unfold readCount
      exact Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw'⟩⟩
  · intro h
    obtain ⟨r,hr⟩ := Finset.card_pos.mp h
    have hw := (Finset.mem_filter.mp hr).2
    have hlt : r.val<(reportCircular (fromDictionary (build xs)) D L).length := by
      rw [reportCircular_length _ _ _ hL]; exact r.isLt
    have he := reportCircular_at xs L hL hlen D r
    rw [hw,hu] at he
    refine ⟨some e,?_,by simp⟩
    rw [getElem!_pos (reportCircular (fromDictionary (build xs)) D L) r.val hlt] at he
    exact List.mem_iff_getElem.mpr ⟨r.val,hlt,he⟩

theorem pair_bound (D : DNAGenome) (L K : ℕ) (hL : 0 < L)
    (ids : Fin D.len → Fin K) (hids : IndexCorrect D L K ids)
    {a b c : ℕ} (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) :
    ∀ p∈pairs K (localCells D L K ids (fromDictionary (build (sampleRecords x y z)))),
      p.2≤D.len := by
  intro p hp
  unfold pairs at hp
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
  rw [←hi]
  by_cases h : ∃ r, ids r=i
  · obtain ⟨r,hr⟩ := h
    rw [←hr,pair_at D L K hL ids hids x y z r]
    unfold readCount
    change (Finset.univ.filter (fun t : Fin D.len => D.window L t=D.window L r)).card≤D.len
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  · rw [pair_unused D L K hL ids _ (sampleRecords_uniform x y z) i (fun r hr => h ⟨r,hr⟩)]
    simp

def evaluate (m : Matcher) (aid n L : ℕ) (D : DNAGenome) (K : ℕ)
    (ids : Fin D.len → Fin K) (representatives : List ℕ)
    (logs : ℕ → ℕ) : Option ℤ :=
  if decide (L≤D.len) && hasAnchor m D L aid then
    let cells := localCells D L K ids m
    if passesPairs (n/3) D.len (representativePairs cells representatives) then
      sparseScore logs (n-2*(n/3)) D.len (pairs K cells)
    else none
  else none

open scoped Classical in
theorem evaluate_spec (D : DNAGenome) (L K n cap : ℕ) (hL : 0 < L)
    (hn : 0 < n/3) (hcap : D.len≤cap)
    (ids : Fin D.len → Fin K) (hids : IndexCorrect D L K ids)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (e : Entry)
    (he : lookup (build (sampleRecords x y z)).root (readWord (x ⟨0,hn⟩))=some e)
    (R : RepFamily L) (hR : R (supportEdges D L)⊆supportEdges D L)
    (indices : List ℕ)
    (hindex : ∀ i,i∈indices ↔ ∃ r : Fin D.len,(ids r).val=i ∧ D.window L r∈R (supportEdges D L)) :
    evaluate (fromDictionary (build (sampleRecords x y z))) e.id n L D K ids indices
      (tableLookup n L cap) =
    if keep L R (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ))
          (x ⟨0,hn⟩) D ∧ tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
    then some (intScore L n D z) else none := by
  classical
  let m := fromDictionary (build (sampleRecords x y z))
  let cs := localCells D L K ids m
  have ha := hasAnchor_iff D L hL (sampleRecords x y z) (sampleRecords_uniform x y z) _ e he
  have hf := local_filter D L K hL ids hids x y z (R (supportEdges D L)) indices hR hindex
  have hs := local_score D L K n hL ids hids x y z
  unfold evaluate
  dsimp only
  rw [capped_sparseScore n L cap _ D.len _ hcap
      (fun p hp => (pair_bound D L K hL ids hids x y z p hp).trans hcap),hs]
  have hk := integerKeep_iff D L (n/3) hn R (CleanHistogramScore.multiplicity y) (x ⟨0,hn⟩)
  by_cases h : L≤D.len ∧ 0 < readCount D L (x ⟨0,hn⟩)
  · have hb : (decide (L≤D.len) && hasAnchor m D L e.id)=true := by
      change (decide (L≤D.len) && hasAnchor (fromDictionary (build (sampleRecords x y z))) D L e.id)=true
      simp [h.1,ha.mpr h.2]
    rw [ite_eq_left hb]
    by_cases hpass : integerPasses L (n/3) D.len (R (supportEdges D L))
        (readCount D L) (CleanHistogramScore.multiplicity y)
    · rw [ite_eq_left (hf.mpr hpass)]
      have hkeep := hk.mp ⟨h.1,h.2,hpass⟩
      simp [hkeep]
    · rw [ite_eq_right (fun hf' => hpass (hf.mp hf'))]
      have hkeep : ¬keep L R (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ))
          (x ⟨0,hn⟩) D := fun hh => hpass (hk.mpr hh).2.2
      simp [hkeep]
  · have hb : ¬(decide (L≤D.len) && hasAnchor m D L e.id)=true := by
      change ¬(decide (L≤D.len) && hasAnchor (fromDictionary (build (sampleRecords x y z))) D L e.id)=true
      simp only [Bool.and_eq_true,decide_eq_true_eq,ha]
      exact h
    rw [ite_eq_right hb]
    have hkeep : ¬keep L R (fun w => (CleanHistogramScore.multiplicity y w:ℝ)/(n/3 : ℕ))
        (x ⟨0,hn⟩) D := fun hh => h ⟨(hk.mpr hh).1,(hk.mpr hh).2.1⟩
    simp [hkeep]

#print axioms hasAnchor_iff
#print axioms pair_bound
#print axioms evaluate_spec
end AssemblyP1.CleanNearEvaluation
