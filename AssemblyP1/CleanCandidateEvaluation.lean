import AssemblyP1.CleanLocalFilter
import AssemblyP1.CleanCanonicalRepresentatives

/-! A single local histogram serves the anchor, filter and score.
The shared matcher and the anchor's dictionary ID are input, rather than
rebuilt for each candidate. -/
namespace AssemblyP1.CleanCandidateEvaluation
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome
open CleanCandidateHistogram CleanCandidateLocalScore CleanLocalFilter
open CleanCandidateFilter CleanIntegerFilter CleanFixedTrie
open CleanReadDictionary CleanCircularMatcher CleanDictionaryMatcher
open CleanHistogramScore CleanAllLengthsStructure CleanSparseCoverageScore
open CleanCertifiedScore CleanLogPrecision

def containsAnchor (K : ℕ) (cells : Array Cell) (anchor : ℕ) : Bool :=
  (List.ofFn (fun i : Fin K => cells[i.val]!)).any
    (fun e => decide (0<e.count) && (e.payload.map Entry.id == some anchor))

theorem containsAnchor_iff (D : DNAGenome) (L K : ℕ) (hL : 0<L)
    (ids : Fin D.len → Fin K) (hids : IndexCorrect D L K ids)
    (xs : List (Block × List (Fin 4))) (hlen : ∀ x∈xs,x.2.length=L)
    (u : DNARead L) (anchor : Entry)
    (hu : lookup (build xs).root (readWord u)=some anchor) :
    containsAnchor K (localCells D L K ids (fromDictionary (build xs))) anchor.id=true ↔
      0<readCount D L u := by
  classical
  unfold containsAnchor
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp he
    subst e
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨hc,hp⟩ := h
    have hex : ∃ r,ids r=i := by
      by_contra! hn
      rw [local_unused D L K hL ids xs hlen i hn] at hc
      omega
    obtain ⟨r,hr⟩ := hex
    rw [←hr,local_payload D L K hL ids hids xs hlen r] at hp
    cases hv : lookup (build xs).root (readWord (D.window L r)) with
    | none => simp [hv] at hp
    | some v =>
      simp [hv] at hp
      have hw := (build_valid xs).2 _ _ v anchor hv hu hp
      have heq := readWord_injective L hw
      unfold readCount
      exact Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩⟩
  · intro hc
    obtain ⟨r,hr⟩ := Finset.card_pos.mp hc
    have he := (Finset.mem_filter.mp hr).2
    refine ⟨_,List.mem_ofFn.mpr ⟨ids r,rfl⟩,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    rw [local_count D L K hL ids hids xs hlen r,
      local_payload D L K hL ids hids xs hlen r,he,hu]
    exact ⟨hc,rfl⟩

/-- An executable local evaluation. Passing the precomputed logarithm
lookup as a function lets the caller use an indexed table. -/
def evaluate (D : DNAGenome) (L K n : ℕ) (ids : Fin D.len → Fin K)
    (matcher : Matcher) (anchor : ℕ) (indices : List ℕ)
    (logs : ℕ → ℕ) : Option ℤ :=
  let cells := localCells D L K ids matcher
  if decide (L≤D.len) && containsAnchor K cells anchor &&
      passesPairs (n/3) D.len (representativePairs cells indices) then
    sparseScore logs (n-2*(n/3)) D.len (pairs K cells)
  else none

open scoped Classical in
theorem evaluate_spec (D : DNAGenome) (L K n : ℕ) (hL : 0<L) (hn : 0<n/3)
    (ids : Fin D.len → Fin K) (hids : IndexCorrect D L K ids)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (R : RepFamily L) (indices : List ℕ) (u : DNARead L) (anchor : Entry)
    (hu : lookup (build (sampleRecords x y z)).root (readWord u)=some anchor)
    (hR : R (supportEdges D L)⊆supportEdges D L)
    (hindex : ∀ i, i∈indices ↔ ∃ r : Fin D.len,(ids r).val=i ∧ D.window L r∈R (supportEdges D L)) :
    evaluate D L K n ids (fromDictionary (build (sampleRecords x y z))) anchor.id indices
      (logTable (n+L)) =
    if keep L R (fun w => EmpiricalDivergence.freq w (n/3) y) u D ∧
      tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
    then some (intScore L n D z) else none := by
  classical
  unfold evaluate
  dsimp only
  have hguard :
      (decide (L≤D.len) &&
        containsAnchor K (localCells D L K ids (fromDictionary (build (sampleRecords x y z)))) anchor.id &&
        passesPairs (n/3) D.len
          (representativePairs (localCells D L K ids (fromDictionary (build (sampleRecords x y z)))) indices))=true ↔
      keep L R (fun w => EmpiricalDivergence.freq w (n/3) y) u D := by
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      containsAnchor_iff D L K hL ids hids _ (sampleRecords_uniform x y z) u anchor hu,
      local_filter D L K hL ids hids x y z _ indices hR hindex]
    rw [and_assoc]
    have he : (fun w => EmpiricalDivergence.freq w (n/3) y) =
        (fun w => (CleanHistogramScore.multiplicity y w : ℝ)/(n/3 : ℕ)) := by
      funext w
      unfold EmpiricalDivergence.freq EmpiricalDivergence.hits CleanHistogramScore.multiplicity
      congr 3
      ext i
      simp
    rw [he]
    exact integerKeep_iff D L (n/3) hn R (CleanHistogramScore.multiplicity y) u
  rw [local_score D L K n hL ids hids x y z]
  by_cases hg : keep L R (fun w => EmpiricalDivergence.freq w (n/3) y) u D
  · rw [ite_eq_left (hguard.mpr hg)]
    simp [hg]
  · rw [ite_eq_right (fun h => hg (hguard.mp h))]
    simp [hg]

#print axioms containsAnchor_iff
#print axioms evaluate_spec
end AssemblyP1.CleanCandidateEvaluation
