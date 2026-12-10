import AssemblyP1.CleanRAMSampleGraphBounds
import AssemblyP1.CleanRAMEulerWinner

/-! Weighting the graph preserves the dense IDs and the exact order of
each outgoing row. No second adjacency construction is necessary. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMWeightedRows
open CleanRAMMachine CleanRAMAdjacencyRows CleanDenseAdjacency
open CleanLargeCountVector CleanWeightedRealizer CleanStackEuler
open CleanObservedGraph CleanVertexIndex CleanArrayPropagation CleanStrongSupport CleanStrongConnectivity
open PopulationReduction CleanFixedTrie ResearchQuestions
variable {w L K E F : ℕ}

theorem rows_cast (s : State w) (base : ℕ)
    (f : Fin E → Fin K) (g : Fin F → Fin K) (h : E=F)
    (he : ∀ i,g (Fin.cast h i)=f i)
    (hr : RowsAt s base (rows f)) : RowsAt s base (rows g) := by
  subst F
  have hfg : g=f := funext he
  rwa [hfg]

theorem strong_cast (f1 f2 : Fin E → Fin K) (g1 g2 : Fin F → Fin K) (h : E=F)
    (he : ∀ i,g1 (Fin.cast h i)=f1 i ∧ g2 (Fin.cast h i)=f2 i)
    (hs : Strong f1 f2) : Strong g1 g2 := by
  subst F
  have h1 : g1=f1 := funext (fun i=>(he i).1)
  have h2 : g2=f2 := funext (fun i=>(he i).2)
  rwa [h1,h2]

theorem vector_rows (s : State w) (base : ℕ) (es : List (DNARead L×Entry)) (m h : ℕ)
    (obs : Arc L (vertexDictionary es).next → ℕ)
    (hr : RowsAt s base (rows (tailAt (arcArray es)))) :
    RowsAt s base (rows (graph (vector m h (arcList es) obs)).tail) := by
  let a := arcArray es
  let xs := vector m h (arcList es) obs
  have he : xs.length=a.size := by simp [xs,vector,a,arcArray]
  apply rows_cast s base (tailAt a) (graph xs).tail he.symm _ hr
  intro i
  have hh := (CleanRAMSampleGraphBounds.row_cast es m h obs (Fin.cast he.symm i)).1
  change (graph xs).tail (Fin.cast he.symm i)=tailAt a (Fin.cast he (Fin.cast he.symm i)) at hh
  simpa using hh

theorem vector_connected (es : List (DNARead L×Entry)) (m h : ℕ)
    (obs : Arc L (vertexDictionary es).next → ℕ)
    (hn : (es.map Prod.fst).Nodup) (hL : 0<L) (hne : 0<(arcArray es).size)
    (hs : strongArcs (arcList es)=true) :
    WeakConn (graph (vector m h (arcList es) obs)).tail
      (graph (vector m h (arcList es) obs)).head Finset.univ := by
  let a := arcArray es
  let xs := vector m h (arcList es) obs
  have he : xs.length=a.size := by simp [xs,vector,a,arcArray]
  have hstrong : Strong (tailAt a) (headAt a) := (strong_dense es hn hL hne).mp hs
  apply strong_weak
  apply strong_cast (tailAt a) (headAt a) _ _ he.symm _ hstrong
  intro i
  have hh := CleanRAMSampleGraphBounds.row_cast es m h obs (Fin.cast he.symm i)
  change (graph xs).tail (Fin.cast he.symm i)=tailAt a (Fin.cast he (Fin.cast he.symm i)) ∧
    (graph xs).head (Fin.cast he.symm i)=headAt a (Fin.cast he (Fin.cast he.symm i)) at hh
  simpa using hh

theorem vector_degree (es : List (DNARead L×Entry)) (m h : ℕ)
    (obs : Arc L (vertexDictionary es).next → ℕ)
    (hn : (es.map Prod.fst).Nodup) (hL : 0<L) (v : Fin (vertexDictionary es).next) :
    ((graph (vector m h (arcList es) obs)).adj v).length≤4 :=
  CleanWeightedWorkBounds.weighted_degree es (fun e=>CleanIntegerArithmetic.roundDiv (h*obs e) m) hn hL v

#print axioms vector_rows
#print axioms vector_connected
#print axioms vector_degree
end AssemblyP1.CleanRAMWeightedRows
