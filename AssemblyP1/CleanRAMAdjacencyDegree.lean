import AssemblyP1.CleanRAMAdjacencySource
import AssemblyP1.CleanArrayPropagation

/-! The stored counts are exactly the shared degree arrays, and the
first stored edge is the source's first-in-index-order edge. These
facts permit subsequent graph tables to reuse the adjacency rows. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMAdjacencyDegree
open CleanRAMMachine CleanRAMArithmetic
open CleanRAMAdjacencyRows CleanObservedGraph CleanDenseAdjacency CleanSuffixBatch CleanArrayPropagation
variable {w L K E : ℕ}

theorem reverse_row (f : Fin E → Fin K) (v : Fin K) :
    (row (rows f) v).reverse=(List.finRange E).filter (fun i=>decide (f i=v)) := by
  unfold row rows
  rw [bucket_at _ _ _ (by omega),List.reverse_reverse]
  congr 1
  funext i
  simp only [Fin.ext_iff]
  by_cases he : (f i).val=v.val <;> simp [he]

theorem row_at (s : State w) (base : ℕ) (f : Fin E → Fin K) (v : Fin K)
    (h : RowsAt s base (rows f)) :
    RowAt s (base+5*v.val) (row (rows f) v) := by
  have hv : v.val< (rows f).size := by rw [rows_size]; omega
  unfold row
  rw [getElem!_pos (rows f) v.val hv]
  exact h v.val hv

theorem degree_out (s : State w) (base : ℕ) (a : Array (Arc L K)) (v : Fin K)
    (h : RowsAt s base (rows (tailAt a))) :
    s.mem (encode w (base+5*v.val))=encode w ((outDegArr a).getD v.val 0) := by
  have hh := (row_at s base (tailAt a) v h).1
  have he := congrArg List.length (reverse_row (tailAt a) v)
  rw [List.length_reverse] at he
  rw [hh,outDegArr_exact,he]

theorem degree_in (s : State w) (base : ℕ) (a : Array (Arc L K)) (v : Fin K)
    (h : RowsAt s base (rows (headAt a))) :
    s.mem (encode w (base+5*v.val))=encode w ((inDegArr a).getD v.val 0) := by
  have hh := (row_at s base (headAt a) v h).1
  have he := congrArg List.length (reverse_row (headAt a) v)
  rw [List.length_reverse] at he
  rw [hh,inDegArr_exact,he]

theorem first_slot (s : State w) (base : ℕ) (f : Fin E → Fin K) (v : Fin K)
    (h : RowsAt s base (rows f)) (e : Fin E)
    (he : ((List.finRange E).filter (fun i=>decide (f i=v))).head?=some e) :
    s.mem (encode w (base+5*v.val+1))=encode w (e.val+1) := by
  have hr := row_at s base f v h
  have hv := reverse_row f v
  have hx : (row (rows f) v).reverse.head?=some e := by rw [hv]; exact he
  cases hxs : (row (rows f) v).reverse with
  | nil => simp [hxs] at hx
  | cons q qs =>
    have hq : q=e := by simpa [hxs] using hx
    have hj : 0<(row (rows f) v).reverse.length := by rw [hxs]; simp
    have hh := hr.2 0 hj
    have hget : (row (rows f) v).reverse[0]=e := by
      apply Eq.trans _ hq
      simp [hxs]
    rw [hget] at hh
    simpa using hh

theorem first_out (s : State w) (base : ℕ) (a : Array (Arc L K)) (v : Fin K)
    (h : RowsAt s base (rows (tailAt a))) (e : Fin a.size)
    (he : (firstOutArr a).getD v.val none=some e) :
    s.mem (encode w (base+5*v.val+1))=encode w (e.val+1) :=
  first_slot s base (tailAt a) v h e ((firstOutArr_spec a v).symm.trans he)

theorem first_in (s : State w) (base : ℕ) (a : Array (Arc L K)) (v : Fin K)
    (h : RowsAt s base (rows (headAt a))) (e : Fin a.size)
    (he : (firstInArr a).getD v.val none=some e) :
    s.mem (encode w (base+5*v.val+1))=encode w (e.val+1) :=
  first_slot s base (headAt a) v h e ((firstInArr_spec a v).symm.trans he)

#print axioms degree_out
#print axioms first_out
end AssemblyP1.CleanRAMAdjacencyDegree
