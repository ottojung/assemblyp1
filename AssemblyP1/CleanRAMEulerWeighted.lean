import AssemblyP1.CleanRAMEulerRealize
import AssemblyP1.CleanWeightedRealizer
import AssemblyP1.CleanBalanceScanRAM

/-! Relate the exact flat winning-vector format to the Euler graph. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerWeighted
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanBalanceScanRAM
open CleanRAMEulerState CleanRAMEulerRead CleanWeightedRealizer CleanStackEuler
open CleanLargeCountVector CleanObservedGraph PopulationReduction CleanArrayFlow
open ResearchQuestions
variable {w L K : ℕ}

theorem record_at (s : State w) (base : ℕ) (xs : Weighted L K)
    (hm : FlatEdges s base (recordOf xs)) (i : Fin xs.length) :
    s.mem (encode w (base+3*i.val))=encode w (xs.get i).1.tail.val ∧
    s.mem (encode w (base+3*i.val+1))=encode w (xs.get i).1.head.val ∧
    s.mem (encode w (base+3*i.val+2))=encode w (xs.get i).2 := by
  induction xs generalizing base with
  | nil => exact Fin.elim0 i
  | cons p xs ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · exact ⟨by simpa using hm.1,by simpa using hm.2.1,by simpa using hm.2.2.1⟩
    · have hh := ih (base+3) hm.2.2.2 j
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem graph_records (s : State w) (base : ℕ) (xs : Weighted L K)
    (hm : FlatEdges s base (recordOf xs)) :
    (∀ i,s.mem (encode w (base+3*i.val))=encode w ((graph xs).tail i).val) ∧
    (∀ i,s.mem (encode w (base+3*i.val+1))=encode w ((graph xs).head i).val) ∧
    RemAt s base (graph xs).mult := by
  refine ⟨?_,?_,?_⟩
  · intro i; rw [graph_tail,weightedAt_get]; exact (record_at s base xs hm i).1
  · intro i; rw [graph_head,weightedAt_get]; exact (record_at s base xs hm i).2.1
  · intro i; rw [graph_mult,weightedAt_get]; exact (record_at s base xs hm i).2.2

theorem graph_flow (xs : Weighted L K) (v : Fin K) :
    flow v (indexedWeights xs)=
      (∑ i ∈ eOut (graph xs).tail v, ((graph xs).mult i:ℤ)) -
      (∑ i ∈ eIn (graph xs).head v, ((graph xs).mult i:ℤ)) := by
  classical
  unfold eOut eIn
  rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_sub_distrib,←List.sum_ofFn]
  unfold flow indexedWeights
  rw [List.map_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_ofFn,Function.comp_apply,
      graph_tail,graph_head,graph_mult,weightedAt_get,List.get_eq_getElem]

theorem validation (xs : Weighted L K) (h : ℕ) (hv : validate L h K xs=true) :
    0<xs.length ∧ 0<h ∧ CleanStackEuler.total (graph xs)=h ∧
    (∀ i,0<(graph xs).mult i) ∧
    CircBalanced (graph xs).tail (graph xs).head (graph xs).mult := by
  unfold validate at hv
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
  have hp := hv.1.1.2
  have hn : 0<xs.length := by
    cases xs with
    | nil => simp at hv
    | cons _ _ => simp
  refine ⟨hn,hv.1.1.1.1.1,(graph_total xs).trans hv.1.2,?_,?_⟩
  · intro i
    rw [graph_mult,weightedAt_get]
    unfold allPositive at hp
    rw [List.all_eq_true] at hp
    simpa using hp (xs.get i) (List.get_mem xs i)
  · intro v
    have hz := (balanced_iff _ _).mp hv.2 v
    rw [graph_flow,sub_eq_zero] at hz
    exact_mod_cast hz

#print axioms graph_records
#print axioms validation
end AssemblyP1.CleanRAMEulerWeighted
