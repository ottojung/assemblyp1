import AssemblyP1.CleanRAMAdjacencyStep

/-! An exact source bucket fold over actual endpoint words. Boundedness
of every final row implies boundedness at each earlier insertion,
so the four-slot layout needs no assumed allocation oracle. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMAdjacencyLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMAdjacencyRows CleanRAMAdjacencyStep CleanSuffixBatch
open CleanRAMCopy (Outside)
variable {w E : ℕ}

def EndpointWords (s : State w) (src off : ℕ) (f : Fin E → ℕ) : List (Fin E) → Prop
  | [] => True
  | e::es => s.mem (encode w (src+off))=encode w (f e) ∧ EndpointWords s (src+7) off f es

def SeqIds (i : ℕ) : List (Fin E) → Prop
  | [] => True
  | e::es => e.val=i ∧ SeqIds (i+1) es

def BoundedFinal (a : Array (List (Fin E))) (f : Fin E → ℕ) (xs : List (Fin E)) : Prop :=
  ∀ i< a.size,((xs.foldl (insertBucket f) a)[i]!).length ≤ 4

theorem bounded_current (a : Array (List (Fin E))) (f : Fin E → ℕ) (xs : List (Fin E))
    (h : BoundedFinal a f xs) :
    ∀ i (hi : i< a.size),a[i].length ≤ 4 := by
  intro i hi
  have hh := h i hi
  rw [fold_at f xs a i hi,List.length_append,List.length_reverse,getElem!_pos a i hi] at hh
  omega

theorem bounded_slot (a : Array (List (Fin E))) (f : Fin E → ℕ) (e : Fin E) (xs : List (Fin E))
    (he : f e< a.size) (h : BoundedFinal a f (e::xs)) : a[f e].length < 4 := by
  have hh := h (f e) he
  rw [List.foldl_cons,fold_at f xs (insertBucket f a e) (f e) (by simpa using he),
    insertBucket_at f a e (f e) he,ite_eq_left rfl,List.length_append,List.length_reverse,
    List.length_cons,getElem!_pos a (f e) he] at hh
  omega

theorem words_before (s t : State w) (src off base len : ℕ) (f : Fin E → ℕ) (xs : List (Fin E))
    (h : EndpointWords s src off f xs) (hoff : off<7) (hs : src+7*xs.length≤ base)
    (hfit : base<2^w) (hf : ∀ p,Outside p base len → t.mem p=s.mem p) :
    EndpointWords t src off f xs := by
  induction xs generalizing src with
  | nil => trivial
  | cons e es ih =>
    simp only [List.length_cons] at hs
    refine ⟨?_,ih (src+7) h.2 (by omega)⟩
    rw [hf _ (by left; rw [encode_exact _ _ (by omega)]; omega)]
    exact h.1

def code (off : ℕ) : Code := .loop 27 (body off)

set_option maxHeartbeats 1000000 in
theorem loop_runs (s : State w) (src base off i : ℕ)
    (f : Fin E → ℕ) (a : Array (List (Fin E))) (xs : List (Fin E))
    (hr : Ready s src base i xs.length) (ha : RowsAt s base a)
    (hbounded : BoundedFinal a f xs) (hall : ∀ e∈xs,f e< a.size)
    (hs : EndpointWords s src off f xs) (hseq : SeqIds i xs)
    (hoff : off<7) (hsep : src+7*xs.length≤ base)
    (hf : base+5*a.size<2^w) (hi : i+xs.length+1<2^w) :
    ∃ t k,Runs (code off) s t k ∧ k≤44*xs.length+1 ∧
      Ready t (src+7*xs.length) base (i+xs.length) 0 ∧
      RowsAt t base (xs.foldl (insertBucket f) a) ∧
      (∀ p,Outside p base (5*a.size) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  induction xs generalizing s src i a with
  | nil => exact ⟨s,1,Runs.done hr.count,by simp,by simpa using hr,ha,fun _ _=>rfl,rfl⟩
  | cons e es ih =>
    have he : f e< a.size := hall e (by simp)
    have hi' : e.val=i := hseq.1
    have hr' : Ready s src base e.val (es.length+1) := by rw [hi']; exact hr
    simp only [List.length_cons] at hsep hi
    obtain ⟨u,hu,hur,hua,huf,hub⟩ :=
      body_runs s src base off es.length a f e hr' hs.1 he hoff (by omega) hf (by omega)
        ha (bounded_current a f _ hbounded) (bounded_slot a f e es he hbounded)
    have huf' (p : Word w) (hp : Outside p base (5*a.size)) : u.mem p=s.mem p :=
      huf p (by unfold Outside at *; omega)
    have hus := words_before s u (src+7) off base (5*a.size) f es hs.2 hoff (by omega) (by omega) huf'
    let b := insertBucket f a e
    have hb : b.size=a.size := insertBucket_size f a e
    have hbb : BoundedFinal b f es := by
      intro j hj
      have hj' : j<a.size := by rwa [hb] at hj
      exact hbounded j hj'
    obtain ⟨t,k,ht,hk,htr,hta,htf,htb⟩ :=
      ih u (src+7) (i+1) b (by rwa [hi'] at hur) hua hbb
        (fun e he=>by rw [hb]; exact hall e (by simp [he])) hus hseq.2 (by omega)
        (by rwa [hb]) (by omega)
    have hg : (s.get 27).val≠0 := by change regVal s 27≠0; rw [hr.count]; simp
    refine ⟨t,1+43+k,Runs.more hg hu ht,?_,?_,hta,?_,htb.trans hub⟩
    · simp only [List.length_cons]; omega
    · constructor
      · rw [htr.source]; simp only [List.length_cons]; omega
      · exact htr.baseReg
      · rw [htr.index]; simp only [List.length_cons]; omega
      · exact htr.count
    · intro p hp
      rw [htf _ (by rwa [hb]),huf' p hp]

#print axioms loop_runs
end AssemblyP1.CleanRAMAdjacencyLoop
