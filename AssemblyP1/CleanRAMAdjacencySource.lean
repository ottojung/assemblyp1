import AssemblyP1.CleanRAMAdjacencyLoop

/-! Bridge the recursive memory representation to the exact array
projections and index order used by CleanDenseAdjacency.rows. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMAdjacencySource
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMArcLoop CleanRAMArcStore CleanRAMAdjacencyLoop
open CleanObservedGraph CleanDenseAdjacency CleanSuffixBatch

variable {w L K E : ℕ}

def offset (incoming : Bool) : ℕ := if incoming then 6 else 5
def endpoint (incoming : Bool) (e : Arc L K) : Fin K :=
  if incoming then e.head else e.tail

theorem arc_get (s : State w) (lo hi src : ℕ) (es : List (Arc L K))
    (h : ArcListAt s lo hi src es) (i : ℕ) (hi' : i< es.length) :
    ArcAt s lo hi (src+7*i) es[i] := by
  induction es generalizing src i with
  | nil => simp at hi'
  | cons e es ih =>
    cases i with
    | zero => exact (by simpa only [Nat.mul_zero,Nat.add_zero,List.getElem_cons_zero] using h.1)
    | succ i =>
      have hh := ih (src+7) h.2 i (by simpa using hi')
      simpa only [Nat.mul_succ,Nat.add_assoc,Nat.add_comm 7,List.getElem_cons_succ] using hh

theorem endpoint_get (s : State w) (lo hi src : ℕ) (es : List (Arc L K))
    (h : ArcListAt s lo hi src es) (incoming : Bool) (i : ℕ) (hi' : i< es.length) :
    s.mem (encode w (src+7*i+offset incoming))=encode w (endpoint incoming es[i]).val := by
  have ha := arc_get s lo hi src es h i hi'
  cases incoming
  · exact ha.2.1
  · exact ha.2.2

theorem words_of_get (s : State w) (src off : ℕ) (f : Fin E → ℕ) (xs : List (Fin E))
    (h : ∀ j (hj : j< xs.length),s.mem (encode w (src+7*j+off))=encode w (f xs[j])) :
    EndpointWords s src off f xs := by
  induction xs generalizing src with
  | nil => trivial
  | cons e es ih =>
    refine ⟨?_,?_⟩
    · have hh := h 0 (by simp)
      change s.mem (encode w (src+7*0+off))=encode w (f e) at hh
      simpa using hh
    · apply ih
      intro j hj
      have hh := h (j+1) (by simpa using hj)
      change s.mem (encode w (src+7*(j+1)+off))=encode w (f es[j]) at hh
      simpa only [Nat.mul_succ,Nat.add_assoc,Nat.add_comm 7] using hh

theorem seq_of_get (i : ℕ) (xs : List (Fin E))
    (h : ∀ j (hj : j< xs.length),xs[j].val=i+j) : SeqIds i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons e es ih =>
    refine ⟨?_,?_⟩
    · have hh := h 0 (by simp)
      change e.val=i+0 at hh
      simpa using hh
    · apply ih
      intro j hj
      have hh := h (j+1) (by simpa using hj)
      simp only [List.getElem_cons_succ] at hh
      omega

theorem seq_finRange (E : ℕ) : SeqIds 0 (List.finRange E) := by
  apply seq_of_get
  intro j hj
  rw [List.getElem_finRange]
  simp

theorem arc_words (s : State w) (lo hi src : ℕ) (a : Array (Arc L K))
    (h : ArcListAt s lo hi src a.toList) (incoming : Bool) :
    EndpointWords s src (offset incoming) (fun i : Fin a.size=>(endpoint incoming a[i]).val) (List.finRange a.size) := by
  apply words_of_get
  intro j hj
  have hj' : j< a.size := by simpa using hj
  have hh := endpoint_get s lo hi src a.toList h incoming j (by simpa using hj')
  rw [Array.getElem_toList] at hh
  rw [List.getElem_finRange]
  exact hh

theorem source_bounded (f : Fin E → Fin K)
    (h : ∀ v : Fin K,(row (rows f) v).length ≤ 4) :
    BoundedFinal (Array.replicate (K+1) []) (fun i=>(f i).val) (List.finRange E) := by
  intro i hi
  have hK : i< K+1 := by simpa using hi
  by_cases hik : i< K
  · exact h ⟨i,hik⟩
  · have he : i=K := by omega
    subst i
    change ((buckets (fun i=>(f i).val) K)[K]!).length ≤ 4
    rw [bucket_at _ _ _ le_rfl,List.length_reverse]
    have hh : (List.finRange E).filter (fun v => (f v).val==K)=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro v _
      have := (f v).isLt
      simp
      omega
    rw [hh]
    simp

#print axioms arc_words
#print axioms source_bounded
end AssemblyP1.CleanRAMAdjacencySource
