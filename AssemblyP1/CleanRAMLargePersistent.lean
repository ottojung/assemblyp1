import AssemblyP1.CleanRAMLargeCandidate
import AssemblyP1.CleanRAMLargeControl

/-! The scan's read-only regions. The input/read pointers are below the
sixteen-word descriptor; the log table follows it, then graph/payload,
then the reusable vector and balance buffers. The actual allocator
must establish this layout; it is not a RAM primitive. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargePersistent
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMLargeControl CleanRAMLargeVectorInit CleanRAMArcLoop
open CleanRAMDenseLookup CleanGraphPayload CleanObservedGraph CleanCappedScore
open CleanRAMCopy (Outside)
variable {n L K : ℕ}

structure Layout (n L K cap lo hi d arc p C E : ℕ) : Prop where
  readBefore : hi≤d
  logBefore : d+16+max 2 cap+1≤arc
  arcBefore : arc+7*E≤p
  fit : endAddr p C E+K<2^width n L

def edge (p C : ℕ) := edgeBase p C
def bound (p C E K : ℕ) := endAddr p C E+K
def Scratch (x : Word (width n L)) (p C E K : ℕ) : Prop :=
  Outside x (edge p C) (bound p C E K-edge p C)

theorem layout_bounds {cap lo hi d arc p C E : ℕ}
    (hl : Layout n L K cap lo hi d arc p C E) :
    d+16<edge p C ∧ arc+7*E≤edge p C ∧ hi≤edge p C ∧
      edge p C<2^width n L ∧ K<2^width n L ∧
      p+2*C<edge p C := by
  have hf := hl.fit
  have hr := hl.readBefore
  have hg := hl.logBefore
  have ha := hl.arcBefore
  unfold endAddr repBase holdBase at hf
  unfold edge edgeBase at *
  omega

structure Persistent (s : State (width n L)) (cap lo hi d arc p : ℕ)
    (a : Array (Arc L K)) (obs : Arc L K → ℕ) (flag : Arc L K → Bool) : Prop where
  static : StaticAt s d n L K (d+16) arc p (capacity a) a.size
  arcs : ArcListAt s lo hi arc a.toList
  dense : DenseAt s p a obs flag
  logs : ∀ j ≤ max 2 cap,s.mem (encode _ (d+16+j))=encode _ (tableLookup n L cap j)

structure GraphBounds (n : ℕ) (a : Array (Arc L K)) (obs : Arc L K → ℕ) : Prop where
  size : a.size≤n
  train : ∀ j : Fin a.size,(arcAt a j).entry.second≤n/3
  holdout : ∀ j : Fin a.size,(arcAt a j).entry.third≤n
  obs : ∀ j : Fin a.size,obs (arcAt a j)≤n/3

theorem arcs_frame {w : ℕ} (s t : State w) (lo hi src : ℕ) (es : List (Arc L K))
    (ha : ArcListAt s lo hi src es)
    (hsrc : ∀ i,src ≤ i → i < src+7*es.length → t.mem (encode w i)=s.mem (encode w i))
    (hread : ∀ i,lo ≤ i → i < hi → t.mem (encode w i)=s.mem (encode w i)) :
    ArcListAt t lo hi src es := by
  induction es generalizing src with
  | nil => trivial
  | cons e es ih =>
    simp only [List.length_cons,Nat.mul_succ] at hsrc
    refine ⟨arc_frame s t lo hi src e ha.1 (fun i hi'=>hsrc _ (by omega) (by omega)) hread,?_⟩
    apply ih (src+7) ha.2
    intro i hi' hj
    exact hsrc i (by omega) (by omega)

theorem persistent_frame (s t : State (width n L)) (cap lo hi d arc p : ℕ)
    (a : Array (Arc L K)) (obs : Arc L K → ℕ) (flag : Arc L K → Bool)
    (hl : Layout n L K cap lo hi d arc p (capacity a) a.size)
    (hp : Persistent s cap lo hi d arc p a obs flag)
    (hm : ∀ x : Word (width n L),Outside x (d+9) 6 → Scratch x p (capacity a) a.size K →
      t.mem x=s.mem x) :
    Persistent t cap lo hi d arc p a obs flag := by
  obtain ⟨hd,ha,hh,hfit,hK,hpfit⟩ := layout_bounds hl
  have hread := hl.readBefore
  have hlog := hl.logBefore
  have harc := hl.arcBefore
  have hb (i : ℕ) (hi' : i<edge p (capacity a))
      (hsep : i < d+9 ∨ d+15 ≤ i) :
      t.mem (encode _ i)=s.mem (encode _ i) := by
    apply hm
    · unfold Outside
      rw [encode_exact _ _ (by omega)]
      exact hsep
    · left
      rw [encode_exact _ _ (by omega)]
      exact hi'
  refine ⟨?_,?_,?_,?_⟩
  · apply static_frame hp.static (by omega)
    intro x hx
    exact hm x (Or.inl hx) (Or.inl (by omega))
  · apply arcs_frame s t lo hi arc a.toList hp.arcs
    · intro i hi' hj
      simp only [Array.length_toList] at hj
      exact hb i (by omega) (Or.inr (by omega))
    · intro i _ hi'
      exact hb i (by omega) (Or.inl (by omega))
  · intro j
    have hj := id_lt_capacity a j
    refine ⟨?_,?_⟩
    · rw [hb _ (by omega) (Or.inr (by omega))]
      exact (hp.dense j).1
    · rw [hb _ (by omega) (Or.inr (by omega))]
      exact (hp.dense j).2
  · intro j hj
    rw [hb _ (by omega) (Or.inr (by omega))]
    exact hp.logs j hj

#print axioms persistent_frame
end AssemblyP1.CleanRAMLargePersistent
