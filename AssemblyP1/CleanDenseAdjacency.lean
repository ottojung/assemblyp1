import AssemblyP1.CleanSuffixBatch
import AssemblyP1.CleanStackEuler
import AssemblyP1.CleanObservedGraph

/-! Materialize the whole incoming and outgoing adjacency arrays in
one pass each. The proof shares the counting-bucket invariant. Unlike
the previous list specification, each row lookup reads one array cell
and never re-evaluates the graph construction. -/
namespace AssemblyP1.CleanDenseAdjacency
open Finset CleanSuffixBatch CleanStackEuler
open SourceFaithfulIs ResearchQuestions OrientedRigidity ExactReadLikelihood
open CleanObservedGraph CleanVertexIndex CleanFixedTrie

variable {m E : ℕ}

def rows (endpoint : Fin E → Fin m) : Array (List (Fin E)) :=
  buckets (fun e => (endpoint e).val) m

def row (a : Array (List (Fin E))) (v : Fin m) : List (Fin E) := a[v.val]!

theorem mem_row (endpoint : Fin E → Fin m) (v : Fin m) (e : Fin E) :
    e∈row (rows endpoint) v ↔ endpoint e=v := by
  unfold row rows
  rw [mem_bucket _ _ _ (by omega : v.val≤ m)]
  exact Fin.ext_iff.symm

theorem row_nodup (endpoint : Fin E → Fin m) (v : Fin m) :
    (row (rows endpoint) v).Nodup := bucket_nodup _ _ _ (by omega)

theorem row_length (endpoint : Fin E → Fin m) (v : Fin m) :
    (row (rows endpoint) v).length=(Finset.univ.filter (fun e => endpoint e=v)).card := by
  classical
  rw [←List.toFinset_card_of_nodup (row_nodup endpoint v)]
  congr 1
  ext e
  simp [mem_row]

theorem row_length_le_four (endpoint : Fin E → Fin m) (v : Fin m)
    (letter : Fin E → Fin 4)
    (hinj : ∀ e f,endpoint e=endpoint f → letter e=letter f → e=f) :
    (row (rows endpoint) v).length≤ 4 := by
  classical
  rw [row_length]
  let S := Finset.univ.filter (fun e => endpoint e=v)
  let f : {e // e∈S} → Fin 4 := fun e => letter e.val
  have hf : Function.Injective f := by
    intro e g h
    apply Subtype.ext
    exact hinj e.val g.val ((Finset.mem_filter.mp e.property).2.trans
      (Finset.mem_filter.mp g.property).2.symm) h
  have h := Fintype.card_le_of_injective f hf
  change Fintype.card {e // e∈S} ≤ Fintype.card (Fin 4) at h
  rw [Fintype.card_coe,Fintype.card_fin] at h
  exact h

def egraph (tail head : Fin E → Fin m) (mult : Fin E → ℕ) : EGraph m E :=
  let a := rows tail
  ⟨tail,head,mult,row a,mem_row tail,row_nodup tail⟩

theorem egraph_degree (tail head : Fin E → Fin m) (mult : Fin E → ℕ)
    (letter : Fin E → Fin 4)
    (hinj : ∀ e f,tail e=tail f → letter e=letter f → e=f) (v : Fin m) :
    ((egraph tail head mult).adj v).length≤ 4 :=
  row_length_le_four _ _ _ hinj

/-- The array-backed graph construction performs E insertions and m+1
row initializations, with one cons per insertion. -/
def rowsWork (m E : ℕ) : ℕ := m+1+E

theorem rows_size (endpoint : Fin E → Fin m) :
    (rows endpoint).size=m+1 := buckets_size _ _

theorem rows_total (endpoint : Fin E → Fin m) :
    (order (fun e => (endpoint e).val) m).length=E :=
  order_length _ _ (fun e => (endpoint e).isLt.le)

#print axioms mem_row
#print axioms row_length_le_four
#print axioms egraph_degree
end AssemblyP1.CleanDenseAdjacency
