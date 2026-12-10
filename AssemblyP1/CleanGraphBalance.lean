import AssemblyP1.CleanObservedGraph
import AssemblyP1.CleanArrayFlow

/-! The indexed array balance decision is equivalent to the original
de Bruijn support balance. Weights are supplied from the integer
count-vector generator, not from a scan of the read universe. -/
namespace AssemblyP1.CleanGraphBalance
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open CleanFixedTrie CleanObservedGraph CleanVertexIndex CleanIndexedEuler
open CleanArrayFlow
open scoped BigOperators

variable {L : ℕ}

def weighted {K : ℕ} (es : List (Arc L K)) (weight : Arc L K → ℕ) :
    List (Fin K × Fin K × ℤ) :=
  es.map (fun e => (e.tail,e.head,(weight e:ℤ)))

theorem arcWords (es : List (DNARead L × Entry)) :
    (arcList es).map Arc.word=es.map Prod.fst := by
  have h := congrArg (List.map Prod.fst) (arcList_labels es)
  simpa [List.map_map,Function.comp_def] using h

theorem tail_eq (es : List (DNARead L × Entry))
    (v : {v // v∈vertexSet ((es.map Prod.fst).toFinset)})
    (e : Arc L (vertexDictionary es).next) (he : e∈arcList es) :
    e.tail=vertexEquiv es v ↔ winPrefix e.word=v.val := by
  have h1 := (arcList_mem es e).mp he |>.2.1
  have h2 := vertexEquiv_spec es v
  constructor
  · intro h
    rw [h] at h1
    exact vertexId_inj _ (CleanFixedTrie.build_valid _) _ _ _ h1 h2
  · intro h
    rw [h,h2] at h1
    exact Option.some.inj h1.symm

theorem head_eq (es : List (DNARead L × Entry))
    (v : {v // v∈vertexSet ((es.map Prod.fst).toFinset)})
    (e : Arc L (vertexDictionary es).next) (he : e∈arcList es) :
    e.head=vertexEquiv es v ↔ winSuffix e.word=v.val := by
  have h1 := (arcList_mem es e).mp he |>.2.2
  have h2 := vertexEquiv_spec es v
  constructor
  · intro h
    rw [h] at h1
    exact vertexId_inj _ (CleanFixedTrie.build_valid _) _ _ _ h1 h2
  · intro h
    rw [h,h2] at h1
    exact Option.some.inj h1.symm

theorem flow_eq (es : List (DNARead L × Entry))
    (huniq : (es.map Prod.fst).Nodup)
    (q : DNARead L → ℕ)
    (weight : Arc L (vertexDictionary es).next → ℕ)
    (hq : ∀ e∈arcList es,weight e=q e.word)
    (v : {v // v∈vertexSet ((es.map Prod.fst).toFinset)}) :
    flow (vertexEquiv es v) (weighted (arcList es) weight) =
      (∑ w∈((es.map Prod.fst).toFinset).filter (fun w => winPrefix w=v.val),(q w:ℤ)) -
      (∑ w∈((es.map Prod.fst).toFinset).filter (fun w => winSuffix w=v.val),(q w:ℤ)) := by
  classical
  let f := fun w : DNARead L =>
    (if winPrefix w=v.val then (q w:ℤ) else 0)-
    (if winSuffix w=v.val then (q w:ℤ) else 0)
  unfold flow weighted
  rw [List.map_map]
  have hm : (arcList es).map
      ((fun (i,j,w) => (if i=vertexEquiv es v then w else 0)-
          (if j=vertexEquiv es v then w else 0)) ∘
        (fun e => (e.tail,e.head,(weight e:ℤ)))) =
      (arcList es).map (f ∘ Arc.word) := by
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply,f,hq e he]
    by_cases hi : e.tail=vertexEquiv es v <;>
      by_cases hj : e.head=vertexEquiv es v <;>
      simp [hi,hj,←tail_eq es v e he,←head_eq es v e he]
  rw [hm,←List.map_map,arcWords,←List.sum_toFinset f huniq]
  unfold f
  rw [Finset.sum_sub_distrib,Finset.sum_filter,Finset.sum_filter]

theorem balanced_graph_iff (es : List (DNARead L × Entry))
    (huniq : (es.map Prod.fst).Nodup)
    (q : DNARead L → ℕ) (weight : Arc L (vertexDictionary es).next → ℕ)
    (hq : ∀ e∈arcList es,weight e=q e.word) :
    balanced (vertexDictionary es).next (weighted (arcList es) weight)=true ↔
      BalancedIndexed ((es.map Prod.fst).toFinset) q := by
  classical
  rw [balanced_iff]
  constructor
  · intro h v hv
    have hflow := h (vertexEquiv es ⟨v,hv⟩)
    rw [flow_eq es huniq q weight hq ⟨v,hv⟩,sub_eq_zero] at hflow
    exact_mod_cast hflow
  · intro h i
    let v := (vertexEquiv es).symm i
    have hi : vertexEquiv es v=i := Equiv.apply_symm_apply _ _
    rw [←hi,flow_eq es huniq q weight hq v,sub_eq_zero]
    exact_mod_cast h v.val v.property

#print axioms flow_eq
#print axioms balanced_graph_iff
end AssemblyP1.CleanGraphBalance
