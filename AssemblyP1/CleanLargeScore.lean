import AssemblyP1.CleanLargeCountVector
import AssemblyP1.CleanLocalFilter
import AssemblyP1.CleanCanonicalRepresentatives

/-! Large candidates are scored without spelling their Euler tours.
The same compact edge list provides the holdout histogram, the
candidate multiplicity and representative observations. -/
namespace AssemblyP1.CleanLargeScore
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open FiniteReadRecovery FiniteReadRecoveryGenome
open CleanFixedTrie CleanObservedGraph CleanVertexIndex CleanIndexedEuler
open CleanObservedIndex CleanGraphBalance CleanLargeCountVector
open CleanIntegerArithmetic CleanIntegerFilter CleanCandidateFilter
open CleanReadDictionary CleanCircularMatcher CleanTrieHistogram CleanLocalFilter
open CleanHistogramScore CleanSparseCoverageScore CleanCertifiedScore CleanLogPrecision
open CleanAllLengthsStructure
open scoped BigOperators

variable {L K a b c : ℕ}

def holdoutPairs (xs : Weighted L K) : List (ℕ × ℕ) :=
  xs.map (fun p => (p.1.entry.third,p.2))

def repPairs (isRep : Arc L K → Bool) (xs : Weighted L K) : List (ℕ × ℕ) :=
  (xs.filter (fun p => isRep p.1)).map (fun p => (p.2,p.1.entry.second))

def source (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) : List (DNARead L × Entry) :=
  edges (build (sampleRecords x y z)) x

theorem source_nodup (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) :
    ((source x y z).map Prod.fst).Nodup :=
  edge_words_nodup _ (build_valid _) x

theorem entry_counts (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (e : Arc L (vertexDictionary (source x y z)).next)
    (he : e∈arcList (source x y z)) :
    e.entry.second=CleanHistogramScore.multiplicity y e.word ∧
      e.entry.third=CleanHistogramScore.multiplicity z e.word := by
  have h := (arcList_mem _ e).mp he |>.1
  have hl := (edges_mem _ (build_valid _) x e.word e.entry).mp h |>.2
  have h2 := second_counts x y z e.word
  have h3 := third_counts x y z e.word
  unfold CleanTrieHistogram.count at h2 h3
  rw [hl] at h2 h3
  exact ⟨h2,h3⟩

theorem sum_arcs {M : Type} [AddCommMonoid M] (es : List (DNARead L × Entry))
    (huniq : (es.map Prod.fst).Nodup) (f : Arc L (vertexDictionary es).next → M)
    (g : DNARead L → M) (hfg : ∀ e∈arcList es,f e=g e.word) :
    ((arcList es).map f).sum=∑ w∈(es.map Prod.fst).toFinset,g w := by
  classical
  rw [List.sum_toFinset g huniq,←arcWords es,List.map_map]
  congr 1
  exact List.map_congr_left hfg

theorem holdout_sum {M : Type} [AddCommMonoid M]
    (x : Fin a → DNARead L) (y : Fin b → DNARead L) (z : Fin c → DNARead L)
    (weight : Arc L (vertexDictionary (source x y z)).next → ℕ)
    (D : DNAGenome)
    (hE : ((source x y z).map Prod.fst).toFinset=supportEdges D L)
    (hw : ∀ e∈arcList (source x y z),weight e=readCount D L e.word)
    (f : ℕ × ℕ → M) :
    ((holdoutPairs ((arcList (source x y z)).map (fun e => (e,weight e)))).map f).sum =
      ∑ w∈supportEdges D L,f (CleanHistogramScore.multiplicity z w,readCount D L w) := by
  classical
  unfold holdoutPairs
  rw [List.map_map,List.map_map,←hE]
  apply sum_arcs _ (source_nodup x y z)
  intro e he
  simp [Function.comp_def,(entry_counts x y z e he).2,hw e he]

open scoped Classical in
theorem large_score (L n : ℕ) (x y : Fin (n/3) → DNARead L)
    (z : Fin (n-2*(n/3)) → DNARead L)
    (weight : Arc L (vertexDictionary (source x y z)).next → ℕ)
    (D : DNAGenome)
    (hE : ((source x y z).map Prod.fst).toFinset=supportEdges D L)
    (hw : ∀ e∈arcList (source x y z),weight e=readCount D L e.word) :
    sparseScore (logTable (n+L)) (n-2*(n/3)) D.len
      (holdoutPairs ((arcList (source x y z)).map (fun e => (e,weight e)))) =
      if tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0
      then some (intScore L n D z) else none := by
  classical
  apply sparseScore_spec
  · exact holdout_sum x y z weight D hE hw Prod.fst
  · exact holdout_sum x y z weight D hE hw
      (fun p => (p.1:ℤ)*(logTable (n+L) p.2:ℤ))

theorem repPairs_mem (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L)
    (weight : Arc L (vertexDictionary (source x y z)).next → ℕ)
    (D : DNAGenome) (R : Finset (DNARead L))
    (hE : ((source x y z).map Prod.fst).toFinset=supportEdges D L)
    (hw : ∀ e∈arcList (source x y z),weight e=readCount D L e.word)
    (hR : R⊆supportEdges D L)
    (isRep : Arc L (vertexDictionary (source x y z)).next → Bool)
    (hRep : ∀ e∈arcList (source x y z),isRep e=true ↔ e.word∈R) :
    ∀ p,p∈repPairs isRep ((arcList (source x y z)).map (fun e => (e,weight e))) ↔
      ∃ w∈R,p=(readCount D L w,CleanHistogramScore.multiplicity y w) := by
  classical
  intro p
  unfold repPairs
  rw [List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨hq',hrep⟩ := List.mem_filter.mp hq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq'
    exact ⟨e.word,(hRep e he).mp hrep,by rw [hw e he,(entry_counts x y z e he).1]⟩
  · rintro ⟨w,hw',rfl⟩
    have hm : w∈(arcList (source x y z)).map Arc.word := by
      rw [arcWords,←List.mem_toFinset,hE]
      exact hR hw'
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hm
    refine ⟨(e,weight e),List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e,he,rfl⟩,
      (hRep e he).mpr (heq ▸ hw')⟩,?_⟩
    rw [hw e he,(entry_counts x y z e he).1,heq]

theorem large_filter (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L)
    (weight : Arc L (vertexDictionary (source x y z)).next → ℕ)
    (D : DNAGenome) (R : Finset (DNARead L))
    (hE : ((source x y z).map Prod.fst).toFinset=supportEdges D L)
    (hw : ∀ e∈arcList (source x y z),weight e=readCount D L e.word)
    (hR : R⊆supportEdges D L)
    (isRep : Arc L (vertexDictionary (source x y z)).next → Bool)
    (hRep : ∀ e∈arcList (source x y z),isRep e=true ↔ e.word∈R) :
    passesPairs b D.len
      (repPairs isRep ((arcList (source x y z)).map (fun e => (e,weight e))))=true ↔
      integerPasses L b D.len R (readCount D L) (CleanHistogramScore.multiplicity y) :=
  passesPairs_iff b D.len R _ _ _ (repPairs_mem x y z weight D R hE hw hR isRep hRep)

#print axioms holdout_sum
#print axioms large_score
#print axioms repPairs_mem
#print axioms large_filter
end AssemblyP1.CleanLargeScore
