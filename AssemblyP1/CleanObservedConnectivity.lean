import AssemblyP1.CleanDenseConnectivity
import AssemblyP1.CleanGraphBalance
import AssemblyP1.CleanArcAdjacency

/-! Connect the array graph test to the actual observed support. -/
namespace AssemblyP1.CleanObservedConnectivity
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open CleanFixedTrie CleanObservedGraph CleanVertexIndex CleanIndexedEuler
open CleanDenseAdjacency CleanDenseConnectivity CleanGraphBalance PopulationReduction

variable {L : ℕ}
def atArc (es : List (DNARead L × Entry)) (i : Fin (arcArray es).size) :=
  (arcArray es)[i]

theorem atArc_mem (es : List (DNARead L × Entry)) (i : Fin (arcArray es).size) :
    atArc es i ∈ arcList es := by
  have h := Array.getElem_mem_toList (xs := arcArray es) i.isLt
  change atArc es i ∈ (arcArray es).toList at h
  rwa [arcArray, List.toList_toArray] at h

theorem words_inj (es : List (DNARead L × Entry)) (hn : (es.map Prod.fst).Nodup) :
    Function.Injective (fun i : Fin (arcArray es).size => (atArc es i).word) := by
  have h : ((arcList es).map Arc.word).Nodup := by rwa [arcWords]
  intro i j hij
  apply Fin.ext
  have hi : i.val < ((arcList es).map Arc.word).length := by
    simpa [arcArray] using i.isLt
  have hj : j.val < ((arcList es).map Arc.word).length := by
    simpa [arcArray] using j.isLt
  apply (h.getElem_inj (hi := hi) (hj := hj)).mp
  rw [List.getElem_map, List.getElem_map]
  change ((arcArray es).toList[i.val]).word = ((arcArray es).toList[j.val]).word
  rw [Array.getElem_toList, Array.getElem_toList]
  exact hij

theorem tail_letter_inj (es : List (DNARead L × Entry)) (hn : (es.map Prod.fst).Nodup)
    (hL : 0 < L) (i j : Fin (arcArray es).size)
    (ht : (atArc es i).tail = (atArc es j).tail)
    (hl : (atArc es i).word ⟨L-1,by omega⟩ = (atArc es j).word ⟨L-1,by omega⟩) :
    i=j := by
  have hi := ((arcList_mem es _).mp (atArc_mem es i)).2.1
  have hj := ((arcList_mem es _).mp (atArc_mem es j)).2.1
  rw [ht] at hi
  have hp := vertexId_inj _ (build_valid _) _ _ _ hi hj
  apply words_inj es hn
  funext k
  by_cases hk : k.val < L-1
  · exact congrFun hp ⟨k.val,hk⟩
  · have he : k = ⟨L-1,by omega⟩ := Fin.ext (by change k.val = L-1; omega)
    simpa only [he] using hl

theorem head_letter_inj (es : List (DNARead L × Entry)) (hn : (es.map Prod.fst).Nodup)
    (hL : 0 < L) (i j : Fin (arcArray es).size)
    (ht : (atArc es i).head = (atArc es j).head)
    (hl : (atArc es i).word ⟨0,hL⟩ = (atArc es j).word ⟨0,hL⟩) :
    i=j := by
  have hi := ((arcList_mem es _).mp (atArc_mem es i)).2.2
  have hj := ((arcList_mem es _).mp (atArc_mem es j)).2.2
  rw [ht] at hi
  have hp := vertexId_inj _ (build_valid _) _ _ _ hi hj
  apply words_inj es hn
  funext k
  by_cases hk : k.val=0
  · have he : k = ⟨0,hL⟩ := Fin.ext hk
    simpa only [he] using hl
  · have h := congrFun hp ⟨k.val-1,by omega⟩
    have he : (⟨k.val-1+1,by omega⟩ : Fin L) = k := Fin.ext (by change k.val-1+1 = k.val; omega)
    simpa only [winSuffix,he] using h

def connectedArcs {K : ℕ} (es : List (Arc L K)) : Bool :=
  let a := es.toArray
  connected (fun i : Fin a.size => a[i].tail) (fun i : Fin a.size => a[i].head)

theorem connected_dense (es : List (DNARead L × Entry)) (hn : (es.map Prod.fst).Nodup)
    (hL : 0 < L) :
    connectedArcs (arcList es)=true ↔
      WeakConn (fun i => (atArc es i).tail) (fun i => (atArc es i).head) Finset.univ := by
  change connected (fun i => (atArc es i).tail) (fun i => (atArc es i).head)=true ↔ _
  apply connected_iff
  · intro v
    exact row_length_le_four _ v (fun i => (atArc es i).word ⟨L-1,by omega⟩)
      (tail_letter_inj es hn hL)
  · intro v
    exact row_length_le_four _ v (fun i => (atArc es i).word ⟨0,hL⟩)
      (head_letter_inj es hn hL)

#print axioms connected_dense
end AssemblyP1.CleanObservedConnectivity
