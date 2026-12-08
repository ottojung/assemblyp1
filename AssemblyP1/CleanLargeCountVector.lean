import AssemblyP1.CleanGraphBalance
import AssemblyP1.CleanIntegerArithmetic

/-! One candidate count vector is computed by a linear scan of the
observed indexed support. All per-edge arithmetic uses the precomputed
representative's empirical count, rather than looking up a string. -/
namespace AssemblyP1.CleanLargeCountVector
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open CleanFixedTrie CleanObservedGraph CleanVertexIndex CleanIndexedEuler
open CleanArrayFlow CleanGraphBalance CleanIntegerArithmetic
open CleanCandidateFilter CleanLargeGenerator
open scoped BigOperators

variable {L K : ℕ}

abbrev Weighted (L K : ℕ) := List (Arc L K × ℕ)

def vector (n h : ℕ) (es : List (Arc L K)) (observed : Arc L K → ℕ) :
    Weighted L K :=
  es.map (fun e => (e,roundDiv (h*observed e) n))

def total (xs : Weighted L K) : ℕ := (xs.map Prod.snd).sum

def allPositive (xs : Weighted L K) : Bool :=
  xs.all (fun p => decide (0 < p.2))

def indexedWeights (xs : Weighted L K) : List (Fin K × Fin K × ℤ) :=
  xs.map (fun p => (p.1.tail,p.1.head,(p.2:ℤ)))

/-- Connectivity is a separate support-only check, performed once before
the length loop. It does not depend on the candidate weights. -/
def validate (L h K : ℕ) (xs : Weighted L K) : Bool :=
  decide (0 < h ∧ 2≤ L) && !xs.isEmpty && allPositive xs &&
    decide (total xs=h) && balanced K (indexedWeights xs)

theorem vector_length (n h : ℕ) (es : List (Arc L K))
    (observed : Arc L K → ℕ) :
    (vector n h es observed).length=es.length := by simp [vector]

theorem vector_total (es : List (DNARead L × Entry))
    (huniq : (es.map Prod.fst).Nodup) (q : DNARead L → ℕ)
    (weight : Arc L (vertexDictionary es).next → ℕ)
    (hq : ∀ e∈arcList es,weight e=q e.word) :
    total ((arcList es).map (fun e => (e,weight e))) =
      ∑ w∈(es.map Prod.fst).toFinset,q w := by
  classical
  unfold total
  rw [List.map_map, List.sum_toFinset q huniq,←arcWords es,List.map_map]
  congr 1
  exact List.map_congr_left hq

theorem vector_positive (es : List (DNARead L × Entry))
    (q : DNARead L → ℕ) (weight : Arc L (vertexDictionary es).next → ℕ)
    (hq : ∀ e∈arcList es,weight e=q e.word)
    (hz : ∀ w,w∉(es.map Prod.fst).toFinset → q w=0) :
    allPositive ((arcList es).map (fun e => (e,weight e)))=true ↔
      SupportExact ((es.map Prod.fst).toFinset) q := by
  classical
  unfold allPositive SupportExact
  rw [List.all_eq_true]
  constructor
  · intro h w
    constructor
    · intro hw
      have hw' : w∈(arcList es).map Arc.word := by
        rw [arcWords]
        exact List.mem_toFinset.mp hw
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw'
      have hp := h (e,weight e) (List.mem_map.mpr ⟨e,he,rfl⟩)
      simp only [decide_eq_true_eq,hq e he] at hp
      exact hp
    · intro hp
      by_contra hw
      rw [hz w hw] at hp
      omega
  · intro h p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    simp only [decide_eq_true_eq,hq e he]
    apply (h e.word).mp
    rw [List.mem_toFinset,←arcWords es]
    exact List.mem_map.mpr ⟨e,he,rfl⟩

theorem validate_iff (es : List (DNARead L × Entry)) (h : ℕ)
    (huniq : (es.map Prod.fst).Nodup) (q : DNARead L → ℕ)
    (weight : Arc L (vertexDictionary es).next → ℕ)
    (hq : ∀ e∈arcList es,weight e=q e.word)
    (hz : ∀ w,w∉(es.map Prod.fst).toFinset → q w=0) :
    validate L h (vertexDictionary es).next ((arcList es).map (fun e => (e,weight e)))=true ↔
      ValidIndexed L h ((es.map Prod.fst).toFinset) q := by
  classical
  unfold validate ValidIndexed
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_map,
    vector_positive es q weight hq hz,vector_total es huniq q weight hq]
  have he : (arcList es).isEmpty=false ↔ ((es.map Prod.fst).toFinset).Nonempty := by
    rw [List.isEmpty_eq_false_iff,Finset.nonempty_iff_ne_empty]
    cases h : es with
    | nil => simp [arcList,vertexDictionary,h]
    | cons e xs =>
      have hlen := arcList_length (e::xs)
      simp only [List.length_cons] at hlen
      constructor
      · intro _
        simp [h]
      · intro _
        intro hn
        rw [hn] at hlen
        simp at hlen
  have he' : (!(arcList es).isEmpty)=true ↔ ((es.map Prod.fst).toFinset).Nonempty := by
    cases h : (arcList es).isEmpty <;> simp_all
  rw [he']
  have hw : indexedWeights ((arcList es).map (fun e => (e,weight e)))=
      weighted (arcList es) weight := by simp [indexedWeights,weighted,List.map_map,Function.comp_def]
  rw [hw,balanced_graph_iff es huniq q weight hq]
  tauto

theorem count_weight (es : List (DNARead L × Entry)) (h n : ℕ) (hn : 0 < n)
    (R : RepMap L) (obs : DNARead L → ℕ)
    (observed : Arc L (vertexDictionary es).next → ℕ)
    (ho : ∀ e∈arcList es,observed e=obs (R (es.map Prod.fst).toFinset e.word))
    (e : Arc L (vertexDictionary es).next) (he : e∈arcList es) :
    roundDiv (h*observed e) n =
      counts L h (es.map Prod.fst).toFinset R (fun w => (obs w:ℝ)/n) e.word := by
  classical
  have hw : e.word∈(es.map Prod.fst).toFinset := by
    rw [List.mem_toFinset,←arcWords es]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  rw [counts_eq_roundDiv _ _ _ _ _ obs _ (fun _ => rfl) hn,ite_eq_left hw,ho e he]

/-- Exact equivalence with the original noncomputable count-vector
validation, once the representative observations and connectivity are
provided. No spelling is performed. -/
theorem rounded_valid_iff (es : List (DNARead L × Entry)) (h n : ℕ) (hn : 0 < n)
    (huniq : (es.map Prod.fst).Nodup)
    (R : RepMap L) (obs : DNARead L → ℕ)
    (observed : Arc L (vertexDictionary es).next → ℕ)
    (ho : ∀ e∈arcList es,observed e=obs (R (es.map Prod.fst).toFinset e.word))
    (hc : PopulationReduction.WeakConn winPrefix winSuffix (es.map Prod.fst).toFinset) :
    validate L h (vertexDictionary es).next (vector n h (arcList es) observed)=true ↔
      ValidCounts L h (es.map Prod.fst).toFinset
        (counts L h (es.map Prod.fst).toFinset R (fun w => (obs w:ℝ)/n)) := by
  classical
  unfold vector
  rw [validate_iff es h huniq _ _ (count_weight es h n hn R obs observed ho)]
  · rw [←validIndexed_iff]
    exact ⟨fun h => ⟨h,hc⟩,And.left⟩
  · intro w hw
    simp [counts,hw]

#print axioms vector_total
#print axioms vector_positive
#print axioms validate_iff
#print axioms rounded_valid_iff
end AssemblyP1.CleanLargeCountVector
