import AssemblyP1.CleanWeightedRealizer
import AssemblyP1.CleanLocalWorkBounds

namespace AssemblyP1.CleanWeightedWorkBounds
open SourceFaithfulIs ResearchQuestions
open CleanWeightedRealizer CleanObservedGraph CleanObservedConnectivity
open CleanDenseAdjacency CleanStackEuler CleanFixedTrie CleanVertexIndex

variable {L : ℕ} (es : List (DNARead L × Entry))
variable (weight : Arc L (vertexDictionary es).next → ℕ)

/-- Weighting an observed edge never increases its outgoing degree.
Consequently the actual stack's search of a row takes at most four
edge examinations. -/
theorem weighted_degree (hn : (es.map Prod.fst).Nodup)
    (hL : 0 < L) (v : Fin (vertexDictionary es).next) :
    ((graph (ws es weight)).adj v).length ≤ 4 := by
  apply egraph_degree _ _ _ (fun i => word (ws es weight) i ⟨L-1,by omega⟩) _ v
  intro i j ht hl
  apply (castIndex_bij es weight).1
  apply tail_letter_inj es hn hL
  · exact (ws_tail es weight i).symm.trans (ht.trans (ws_tail es weight j))
  · exact (congrFun (ws_word es weight i) _).symm.trans
      (hl.trans (congrFun (ws_word es weight j) _))

/-- A bound on the maximum number of outgoing edge examinations
charged to all fuel steps of the actual weighted stack traversal. -/
def examinationBudget {m E : ℕ} (g : EGraph m E) (fuel : ℕ) :=
  fuel * (List.finRange m |>.map (fun v => (g.adj v).length) |>.foldl max 0)

theorem fold_max_le (xs : List ℕ) (a b : ℕ)
    (ha : a≤b) (hx : ∀ x∈xs,x≤b) : xs.foldl max a ≤ b := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max a x) (max_le ha (hx x (by simp)))
      (fun y hy => hx y (by simp [hy]))

theorem weighted_examination_budget (hn : (es.map Prod.fst).Nodup) (hL : 0<L) :
    examinationBudget (graph (ws es weight)) (2*total (graph (ws es weight))+1)
      ≤ 8*total (graph (ws es weight))+4 := by
  have hd : ((List.finRange (vertexDictionary es).next).map
      (fun v => ((graph (ws es weight)).adj v).length)).foldl max 0 ≤ 4 := by
    apply fold_max_le _ _ _ (by decide)
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact weighted_degree es weight hn hL v
  unfold examinationBudget
  calc
    _ ≤ (2*total (graph (ws es weight))+1)*4 := Nat.mul_le_mul_left _ hd
    _ = _ := by omega

#print axioms weighted_degree
#print axioms weighted_examination_budget
end AssemblyP1.CleanWeightedWorkBounds
