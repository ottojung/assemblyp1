import AssemblyP1.CleanRAMGraphPayloadRows
import AssemblyP1.CleanRAMPreparedLarge
import AssemblyP1.CleanWeightedRealizer

/-! Actual sample bounds and the exact unguarded payload. On rejection the
large option is none irrespective of representative data. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMSampleGraphBounds
open CleanTrieHistogram ResearchQuestions CleanFixedTrie CleanReadDictionary CleanObservedIndex
open CleanObservedGraph CleanVertexIndex CleanGraphPayload CleanGraphAssignment
open CleanLargeScore CleanMainComposition CleanLargeCountVector CleanRAMLargePersistent
open CleanWeightedRealizer CleanStackEuler CleanDenseAdjacency CleanArrayPropagation
open CleanStrongSupport CleanStrongConnectivity PopulationReduction
variable {L A B C : ℕ}

def info (x : Fin A → DNARead L) (y : Fin B → DNARead L) (z : Fin C → DNARead L) :
    LargeInfo L (vertexDictionary (source x y z)).next :=
  let a := arcArray (source x y z)
  let asn := assignment L _ a
  fromAssignment a asn.rep asn.flag

theorem member (x : Fin A → DNARead L) (y : Fin B → DNARead L)
    (z : Fin C → DNARead L) (i : Fin (arcArray (source x y z)).size) :
    arcAt (arcArray (source x y z)) i∈arcList (source x y z) := by
  simpa only [arcArray,List.toList_toArray,arcAt] using arc_mem_toList (arcArray (source x y z)) i

theorem bounds (n : ℕ) (x y : Fin (n/3) → DNARead L)
    (z : Fin (n-2*(n/3)) → DNARead L) :
    GraphBounds n (arcArray (source x y z)) (info x y z).observed := by
  let es := source x y z
  let a := arcArray es
  have hd := build_next_le (sampleRecords x y z)
  have hlen : (sampleRecords x y z).length=n := by
    simp [sampleRecords,records]
    omega
  rw [hlen] at hd
  refine ⟨?_,?_,?_,?_⟩
  · rw [arcArray_size]
    exact (edges_length _ x).trans hd
  · intro i
    rw [source_arc_second x y z _ (member x y z i)]
    exact CleanCounterWidth.multiplicity_le _ _
  · intro i
    have hh := third_counts x y z (arcAt a i).word
    unfold CleanTrieHistogram.count at hh
    rw [source_arc_lookup x y z _ (member x y z i)] at hh
    change (arcAt a i).entry.third= _ at hh
    change (arcAt a i).entry.third≤n
    rw [hh]
    exact (CleanCounterWidth.multiplicity_le _ _).trans (by omega)
  · intro i
    let asn := assignment L _ a
    change (fromAssignment a asn.rep asn.flag).observed (arcAt a i)≤n/3
    rw [(fromAssignment_at a asn.rep asn.flag (source_id_inj x y z) i).1,
      source_arc_second x y z _ (member x y z (asn.rep i))]
    exact CleanCounterWidth.multiplicity_le _ _

theorem row_cast (es : List (DNARead L × Entry)) (m h : ℕ)
    (obs : Arc L (vertexDictionary es).next → ℕ) :
    let a := arcArray es
    let xs := vector m h (arcList es) obs
    let f : Fin xs.length → Fin a.size := Fin.cast (by simp [xs,vector,a,arcArray])
    ∀ i, (graph xs).tail i=tailAt a (f i) ∧ (graph xs).head i=headAt a (f i) := by
  dsimp only
  intro i
  rw [graph_tail,graph_head,weightedAt_get]
  have hi : i.val < (arcList es).length := by simpa [vector] using i.isLt
  change ((arcList es).map (fun e=>(e,CleanIntegerArithmetic.roundDiv (h*obs e) m)))[i.val].1.tail =
      (arcList es)[i.val].tail ∧
    ((arcList es).map (fun e=>(e,CleanIntegerArithmetic.roundDiv (h*obs e) m)))[i.val].1.head =
      (arcList es)[i.val].head
  simp

#print axioms bounds
#print axioms row_cast
end AssemblyP1.CleanRAMSampleGraphBounds
