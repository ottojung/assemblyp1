import AssemblyP1.CleanRAMVertexArcs
import AssemblyP1.CleanDenseAdjacency

/-! Bounded-degree adjacency rows use five words: count followed by
four edge-ID+1 slots. Source buckets prepend in increasing edge order;
the representation stores that list in reverse, so one append suffices.
Reading the row backwards recovers the exact source order. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMAdjacencyRows
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMCopy (Outside)
open CleanSuffixBatch
variable {w E : ℕ}

def RowAt (s : State w) (base : ℕ) (xs : List (Fin E)) : Prop :=
  s.mem (encode w base)=encode w xs.length ∧
  ∀ j (hj : j< xs.reverse.length),
    s.mem (encode w (base+1+j))=encode w (xs.reverse[j].val+1)

def RowsAt (s : State w) (base : ℕ) (a : Array (List (Fin E))) : Prop :=
  ∀ i (hi : i< a.size),RowAt s (base+5*i) a[i]

theorem row_frame (s t : State w) (base : ℕ) (xs : List (Fin E))
    (h : RowAt s base xs) (hsize : xs.length ≤ 4)
    (hf : ∀ j<5,t.mem (encode w (base+j))=s.mem (encode w (base+j))) :
    RowAt t base xs := by
  refine ⟨?_,?_⟩
  · have hh := hf 0 (by decide)
    simpa using hh.trans h.1
  · intro j hj
    have hlen : j< xs.length := by simpa using hj
    rw [show base+1+j=base+(1+j) by omega,hf _ (by omega)]
    simpa only [Nat.add_assoc] using h.2 j hj

theorem row_push (s t : State w) (base : ℕ) (xs : List (Fin E)) (e : Fin E)
    (h : RowAt s base xs)
    (hc : t.mem (encode w base)=encode w (xs.length+1))
    (he : t.mem (encode w (base+1+xs.length))=encode w (e.val+1))
    (hf : ∀ j< xs.length,t.mem (encode w (base+1+j))=s.mem (encode w (base+1+j))) :
    RowAt t base (e::xs) := by
  refine ⟨hc,?_⟩
  intro j hj
  have hj' : j< xs.length+1 := by simpa using hj
  by_cases hlt : j< xs.length
  · have hlt' : j< xs.reverse.length := by simpa using hlt
    rw [hf j hlt,h.2 j hlt']
    congr 2
    have hh : (e::xs).reverse[j]=xs.reverse[j] := by
      simp only [List.reverse_cons,List.getElem_append_left hlt']
    exact congrArg Fin.val hh.symm
  · have hjEq : j=xs.length := by omega
    subst j
    rw [he]
    congr 2
    simp only [List.reverse_cons,List.getElem_append_right (by simp : xs.reverse.length≤xs.length),List.length_reverse,Nat.sub_self,List.getElem_cons_zero]

theorem rows_zero (s : State w) (base K : ℕ)
    (hz : ∀ i<5*K,s.mem (encode w (base+i))=encode w 0) :
    RowsAt s base (Array.replicate K ([] : List (Fin E))) := by
  intro i hi
  have hlt : i< K := by simpa using hi
  rw [Array.getElem_replicate]
  refine ⟨hz (5*i) (by omega),?_⟩
  intro j hj
  simp at hj

theorem rows_push (s t : State w) (base : ℕ) (a : Array (List (Fin E)))
    (f : Fin E → ℕ) (e : Fin E) (he : f e< a.size)
    (ha : RowsAt s base a) (hsize : ∀ i (hi : i< a.size),a[i].length ≤ 4)
    (hfit : base+5*a.size<2^w)
    (hnew : RowAt t (base+5*f e) (e::a[f e]))
    (hf : ∀ p,Outside p (base+5*f e) 5 → t.mem p=s.mem p) :
    RowsAt t base (insertBucket f a e) := by
  intro i hi
  have hi' : i< a.size := by simpa using hi
  have hval := insertBucket_at f a e i hi'
  rw [getElem!_pos (insertBucket f a e) i hi,getElem!_pos a i hi'] at hval
  rw [hval]
  by_cases h : f e=i
  · subst i
    simpa using hnew
  · rw [ite_eq_right h]
    apply row_frame s t _ _ (ha i hi') (hsize i hi')
    intro j hj
    apply hf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega

#print axioms row_push
#print axioms rows_push
end AssemblyP1.CleanRAMAdjacencyRows
