import AssemblyP1.CleanRAMGraphCompactStep

/-! A fixed scan compacts the support table in increasing dictionary-ID
order. Its output is exactly the source filterMap, not just a permutation. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphCompactLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMGraphCells CleanRAMGraphCompactEmit CleanRAMGraphCompactStep CleanFixedTrie ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L : ℕ}

abbrev E (L : ℕ) := DNARead L × Entry

def InputCells (s : State w) (lo hi src : ℕ) : List (Option (E L)) → Prop
  | [] => True
  | p::ps => CellAt s lo hi src p ∧ InputCells s lo hi (src+4) ps

def EdgeListAt (s : State w) (lo hi dst : ℕ) : List (E L) → Prop
  | [] => True
  | p::ps => EdgeAt s lo hi dst p ∧ EdgeListAt s lo hi (dst+5) ps

def Indexed (i : ℕ) : List (Option (E L)) → Prop
  | [] => True
  | p::ps => (∀ q,p=some q → q.2.id=i) ∧ Indexed (i+1) ps

def code : Code := .loop 26 CleanRAMGraphCompactStep.body

theorem input_frame (s t : State w) (lo hi src : ℕ) (xs : List (Option (E L)))
    (h : InputCells s lo hi src xs)
    (hf : ∀ j<4*xs.length,t.mem (encode w (src+j))=s.mem (encode w (src+j)))
    (hr : ∀ j,lo≤j → j< hi → t.mem (encode w j)=s.mem (encode w j)) :
    InputCells t lo hi src xs := by
  induction xs generalizing src with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨cell_frame s t lo hi src p h.1 (fun j hj=>hf j (by simp only [List.length_cons]; omega)) hr,?_⟩
    apply ih (src+4) h.2
    intro j hj
    rw [show src+4+j=src+(4+j) by omega]
    apply hf
    simp only [List.length_cons]
    omega

theorem length_step (p : Option (E L)) (ps : List (Option (E L))) :
    ((p::ps).filterMap id).length=size p+(ps.filterMap id).length := by
  cases p <;> simp [size,Nat.add_comm]

theorem compact_length (xs : List (Option (E L))) : (xs.filterMap id).length≤ xs.length := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [length_step]
    have h : size p≤1 := by cases p <;> simp [size]
    simp only [List.length_cons]
    omega

theorem edge_frame (s t : State w) (lo hi dst : ℕ) (p : E L)
    (h : EdgeAt s lo hi dst p)
    (hf : ∀ j<5,t.mem (encode w (dst+j))=s.mem (encode w (dst+j)))
    (hr : ∀ j,lo≤j → j< hi → t.mem (encode w j)=s.mem (encode w j)) :
    EdgeAt t lo hi dst p :=
  ⟨cell_frame s t lo hi dst (some p) h.1 (fun j hj=>hf j (by omega)) hr,
    (hf 4 (by decide)).trans h.2⟩

set_option maxHeartbeats 1000000 in
theorem loop_runs (s : State w) (src dst i emitted lo hi : ℕ)
    (xs : List (Option (E L))) (hr : Ready s src dst i xs.length emitted)
    (hc : InputCells s lo hi src xs) (hid : Indexed i xs)
    (hs : src+4*xs.length≤ dst) (hd : dst+5*xs.length<2^w)
    (hinput : hi≤ dst) (he : emitted+xs.length<2^w) (hi' : i+xs.length<2^w)
    (hw : 4<2^w) :
    ∃ t k,Runs code s t k ∧ k≤87*xs.length+1 ∧
      Ready t (src+4*xs.length) (dst+5*(xs.filterMap id).length) (i+xs.length) 0
        (emitted+(xs.filterMap id).length) ∧
      EdgeListAt t lo hi dst (xs.filterMap id) ∧
      (∀ a,Outside a dst (5*(xs.filterMap id).length) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  induction xs generalizing s src dst i emitted with
  | nil =>
    exact ⟨s,1,Runs.done hr.count,by simp,by simpa using hr,trivial,fun _ _=>rfl,rfl⟩
  | cons p ps ih =>
    simp only [List.length_cons] at hs hd he hi'
    have hsize : size p≤1 := by cases p <;> simp [size]
    obtain ⟨v,j,hv,hj,hvr,hEdge,hvf,hvb⟩ :=
      body_runs s src dst i ps.length emitted lo hi p hr hc.1 hid.1
        (by omega) (by omega) hinput (by omega) (by omega) hw
    have hvCells : InputCells v lo hi (src+4) ps := by
      apply input_frame s v lo hi _ _ hc.2
      · intro k hk
        apply hvf
        unfold Outside
        rw [encode_exact _ _ (by omega)]
        omega
      · intro k hk hki
        apply hvf
        unfold Outside
        rw [encode_exact _ _ (by omega)]
        omega
    obtain ⟨t,k,ht,hk,htr,hEdges,htf,htb⟩ :=
      ih v (src+4) (dst+5*size p) (i+1) (emitted+size p) hvr hvCells hid.2
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.count]; simp
    have hlen := length_step p ps
    have hcl := compact_length ps
    refine ⟨t,1+j+k,Runs.more hg hv ht,by simp only [List.length_cons]; omega,?_,?_,?_,htb.trans hvb⟩
    · constructor
      · rw [htr.source]; simp only [List.length_cons]; omega
      · rw [htr.dest,hlen]; omega
      · rw [htr.index]; simp only [List.length_cons]; omega
      · exact htr.count
      · rw [htr.emittedReg,hlen]; omega
    · cases p with
      | none => simpa [size] using hEdges
      | some q =>
        change EdgeAt t lo hi dst q ∧ EdgeListAt t lo hi (dst+5) (ps.filterMap id)
        refine ⟨?_,by simpa [size] using hEdges⟩
        apply edge_frame v t lo hi dst q (hEdge q rfl)
        · intro z hz
          apply htf
          unfold Outside
          rw [encode_exact _ _ (by omega)]
          left
          simp [size]
          omega
        · intro z hz hz'
          apply htf
          unfold Outside
          rw [encode_exact _ _ (by omega)]
          left
          simp [size]
          omega
    · intro a ha
      have htout : Outside a (dst+5*size p) (5*(ps.filterMap id).length) := by
        unfold Outside at *
        rw [hlen] at ha
        omega
      have hvout : Outside a dst (5*size p) := by
        unfold Outside at *
        rw [hlen] at ha
        omega
      rw [htf a htout,hvf a hvout]

#print axioms loop_runs
end AssemblyP1.CleanRAMGraphCompactLoop
