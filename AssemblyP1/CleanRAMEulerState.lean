import AssemblyP1.CleanRAMEulerStack

/-! Concrete memory view of the source Euler state. The row table and
head fields are read-only, and weights are residual counters. The three
stacks store the reverse of the source top-first lists. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerState
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMAdjacencyRows CleanRAMEulerRead CleanStackEuler
open CleanRAMReachStack (StackAt frame_stack)
open CleanRAMCopy (Outside)
variable {w K E h : ℕ}

structure Layout (K E h : ℕ) where
  row : ℕ
  edge : ℕ
  vs : ℕ
  es : ℕ
  out : ℕ
  rowSep : row+5*K≤edge
  edgeSep : edge+3*E≤vs
  vsSep : vs+h+1≤es
  esSep : es+h≤out

def Fits (l : Layout K E h) (w : ℕ) : Prop := l.out+h+1<2^w

structure FixedAt (s : State w) (l : Layout K E h) (g : EGraph K E) : Prop where
  rows : ∀ v,RowAt s (l.row+5*v.val) (g.adj v)
  heads : ∀ e,s.mem (encode w (l.edge+3*e.val+1))=encode w (g.head e).val

structure Bases (s : State w) (l : Layout K E h) : Prop where
  rowReg : regVal s 18=l.row
  weightReg : regVal s 16=l.edge
  vertexReg : regVal s 11=l.vs
  edgeReg : regVal s 13=l.es
  outReg : regVal s 15=l.out

structure StateAt (s : State w) (l : Layout K E h) (g : EGraph K E) (q : EState g) : Prop where
  bases : Bases s l
  vCount : regVal s 12=q.vStack.length
  eCount : regVal s 14=q.eStack.length
  oCount : regVal s 17=q.outRev.length
  rem : RemAt s l.edge (getRem g q)
  vs : StackAt s l.vs q.vStack
  es : StackAt s l.es q.eStack
  out : StackAt s l.out q.outRev

theorem bases_frame {s t : State w} {l : Layout K E h}
    (hs : Bases s l) (hf : ∀ r∈[(11:Reg),13,15,16,18],regVal t r=regVal s r) :
    Bases t l :=
  ⟨(hf 18 (by decide)).trans hs.rowReg,(hf 16 (by decide)).trans hs.weightReg,
    (hf 11 (by decide)).trans hs.vertexReg,(hf 13 (by decide)).trans hs.edgeReg,
    (hf 15 (by decide)).trans hs.outReg⟩

theorem state_mem {s t : State w} {l : Layout K E h} {g : EGraph K E} {q : EState g}
    (hs : StateAt s l g q) (hm : t.mem=s.mem)
    (hf : ∀ r∈[(11:Reg),12,13,14,15,16,17,18],regVal t r=regVal s r) :
    StateAt t l g q := by
  refine ⟨bases_frame hs.bases (fun r hr=>hf r (by simp at hr ⊢; tauto)),
    (hf 12 (by decide)).trans hs.vCount,(hf 14 (by decide)).trans hs.eCount,
    (hf 17 (by decide)).trans hs.oCount,?_,?_,?_,?_⟩
  · intro e; rw [hm]; exact hs.rem e
  · intro i hi; rw [hm]; exact hs.vs i hi
  · intro i hi; rw [hm]; exact hs.es i hi
  · intro i hi; rw [hm]; exact hs.out i hi

theorem fixed_mem {s t : State w} {l : Layout K E h} {g : EGraph K E}
    (hs : FixedAt s l g) (hm : t.mem=s.mem) : FixedAt t l g := by
  refine ⟨?_,?_⟩
  · intro v
    refine ⟨?_,?_⟩
    · rw [hm]; exact (hs.rows v).1
    · intro j hj; rw [hm]; exact (hs.rows v).2 j hj
  · intro e; rw [hm]; exact hs.heads e

theorem fixed_frame {s t : State w} {l : Layout K E h} {g : EGraph K E}
    (hs : FixedAt s l g) (hdeg : ∀ v,(g.adj v).length≤4)
    (hf : Fits l w)
    (hm : ∀ x : Word w,x.val<l.edge → t.mem x=s.mem x)
    (hh : ∀ e : Fin E,t.mem (encode w (l.edge+3*e.val+1))=s.mem (encode w (l.edge+3*e.val+1))) :
    FixedAt t l g := by
  refine ⟨?_,?_⟩
  · intro v
    apply row_frame s t _ _ (hs.rows v) (hdeg v)
    intro j hj
    apply hm
    have hv := v.isLt
    have hr := l.rowSep
    have he := l.edgeSep
    have hv' := l.vsSep
    have ho := l.esSep
    unfold Fits at hf
    rw [encode_exact _ _ (by omega)]
    omega
  · intro e; rw [hh e]; exact hs.heads e

theorem state_bounds (g : EGraph K E) (q : EState g)
    (hc : Conserved g q) (hs : StackRel g q) :
    q.eStack.length+q.outRev.length≤total g ∧ q.vStack.length≤total g+1 ∧
      ∀ e,getRem g q e≤total g := by
  have hsum := sum_conserved g q hc
  simp only [List.length_append] at hsum
  refine ⟨by omega,?_,?_⟩
  · rcases hs with ⟨hv,_⟩|⟨_,hv⟩
    · simp [hv]
    · omega
  · intro e
    have he := hc e
    have hm : g.mult e≤total g := by
      unfold total
      exact Finset.single_le_sum (fun i _=>Nat.zero_le (g.mult i)) (Finset.mem_univ e)
    omega

def Frame (l : Layout K E h) (s t : State w) : Prop :=
  ∀ x : Word w,x.val<l.edge ∨ l.out+h≤x.val → t.mem x=s.mem x

theorem frame_trans {l : Layout K E h} {s t u : State w}
    (h1 : Frame l s t) (h2 : Frame l t u) : Frame l s u :=
  fun x hx=>(h2 x hx).trans (h1 x hx)

#print axioms state_bounds
#print axioms fixed_frame
end AssemblyP1.CleanRAMEulerState
