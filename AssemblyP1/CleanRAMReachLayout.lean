import AssemblyP1.CleanRAMReachRow
import AssemblyP1.CleanDenseConnectivity

/-! Read-only graph layout and mutable visited/stack state.
The stack capacity includes duplicate pending vertices. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMReachLayout
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMReachStack CleanRAMReachMarks CleanRAMReachNeighborRead
open CleanRAMAdjacencyRows CleanRAMAdjacencyDegree CleanRAMAdjacencySource CleanRAMArcLoop
open CleanDenseAdjacency CleanObservedGraph
variable {w K E L : ℕ}

structure Layout (K E : ℕ) where
  arc : ℕ
  out : ℕ
  inc : ℕ
  marks : ℕ
  stack : ℕ
  arcSep : arc+7*E≤ out
  outSep : out+5*(K+1)≤ inc
  incSep : inc+5*(K+1)≤ marks
  stackEq : stack=marks+K

structure FixedAt (s : State w) (l : Layout K E) (tail head : Fin E → Fin K) : Prop where
  tailAt : EndpointsAt s l.arc 5 tail
  headAt : EndpointsAt s l.arc 6 head
  outAt : RowsAt s l.out (rows tail)
  incAt : RowsAt s l.inc (rows head)

structure DegreeBound (tail head : Fin E → Fin K) : Prop where
  outBound : ∀ v : Fin K,(row (rows tail) v).length ≤ 4
  incBound : ∀ v : Fin K,(row (rows head) v).length ≤ 4

structure Regs (s : State w) (l : Layout K E) : Prop where
  arcReg : regVal s 16=l.arc
  markReg : regVal s 17=l.marks
  stackReg : regVal s 18=l.stack
  incReg : regVal s 20=l.inc
  vertexReg : regVal s 21=K
  outReg : regVal s 24=l.out
  edgeReg : regVal s 28=E

structure Ready (s : State w) (l : Layout K E) (st : CleanDenseReachability.State K) : Prop where
  regs : Regs s l
  count : regVal s 19=st.todo.length
  marked : MarksAt s l.marks st
  todoAt : StackAt s l.stack st.todo

theorem fixed_frame (s t : State w) (l : Layout K E) (tail head : Fin E → Fin K)
    (h : FixedAt s l tail head) (hd : DegreeBound tail head)
    (hfit : l.marks<2^w)
    (hf : ∀ p : Word w,p.val< l.marks → t.mem p=s.mem p) :
    FixedAt t l tail head := by
  have ht (off : ℕ) (f : Fin E → Fin K) (he : EndpointsAt s l.arc off f) (hoff : off<7) :
      EndpointsAt t l.arc off f := by
    intro e
    rw [hf _ (by rw [encode_exact _ _ (by have := e.isLt; have := l.arcSep; have := l.outSep; have := l.incSep; omega)]; have := e.isLt; have := l.arcSep; have := l.outSep; have := l.incSep; omega)]
    exact he e
  have hr (base : ℕ) (f : Fin E → Fin K) (ha : RowsAt s base (rows f))
      (hb : ∀ v : Fin K,(row (rows f) v).length ≤ 4) (hsep : base+5*(K+1)≤ l.marks) :
      RowsAt t base (rows f) := by
    intro i hi
    have hi' : i< K+1 := by simpa only [rows_size] using hi
    have hlen : ((rows f)[i]).length ≤ 4 := by
      have hh := CleanRAMAdjacencySource.source_bounded f hb i (by simp; omega)
      change ((rows f)[i]!).length ≤ 4 at hh
      rwa [getElem!_pos (rows f) i hi] at hh
    apply row_frame s t _ _ (ha i hi) hlen
    intro j hj
    apply hf
    rw [encode_exact _ _ (by omega)]
    omega
  exact ⟨ht 5 tail h.tailAt (by decide),ht 6 head h.headAt (by decide),
    hr l.out tail h.outAt hd.outBound (by have := l.outSep; have := l.incSep; omega),
    hr l.inc head h.incAt hd.incBound l.incSep⟩

theorem regs_frame (s t : State w) (l : Layout K E) (h : Regs s l)
    (hf : ∀ r∈[(16 : Reg),17,18,20,21,24,28],regVal t r=regVal s r) : Regs t l :=
  ⟨(hf 16 (by decide)).trans h.arcReg,(hf 17 (by decide)).trans h.markReg,
   (hf 18 (by decide)).trans h.stackReg,(hf 20 (by decide)).trans h.incReg,
   (hf 21 (by decide)).trans h.vertexReg,(hf 24 (by decide)).trans h.outReg,
   (hf 28 (by decide)).trans h.edgeReg⟩

theorem fixed_of_arcs (s : State w) (l : Layout K E) (a : Array (Arc L K))
    (hE : a.size=E)
    (lo hi : ℕ) (ha : ArcListAt s lo hi l.arc a.toList)
    (ho : RowsAt s l.out (rows (fun i : Fin E=>a[Fin.cast hE.symm i].tail)))
    (hi' : RowsAt s l.inc (rows (fun i : Fin E=>a[Fin.cast hE.symm i].head))) :
    FixedAt s l (fun i=>a[Fin.cast hE.symm i].tail) (fun i=>a[Fin.cast hE.symm i].head) := by
  subst E
  refine ⟨?_,?_,ho,hi'⟩
  · intro e
    have hh := endpoint_get s lo hi l.arc a.toList ha false e.val (by simp)
    rw [Array.getElem_toList] at hh
    exact hh
  · intro e
    have hh := endpoint_get s lo hi l.arc a.toList ha true e.val (by simp)
    rw [Array.getElem_toList] at hh
    exact hh

#print axioms fixed_frame
#print axioms fixed_of_arcs
end AssemblyP1.CleanRAMReachLayout
