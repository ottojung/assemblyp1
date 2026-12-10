import AssemblyP1.CleanRAMGraphGatherStep

/-! Fixed loop over the actual first-block reads. Each successful
dictionary lookup overwrites its indexed cell. The proof folds the
same source update; the program does not materialize the source list. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphGatherLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMPlacement CleanRAMDictionaryBlock CleanRAMGraphCells CleanRAMGraphGatherStep
open CleanFixedTrie CleanIndexedOverwrite CleanCircularMatcher CleanObservedIndex ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def ReadsAt (s : State w) (ptr : ℕ) : List (DNARead L) → Prop
  | [] => True
  | u::us => ReadAt s ptr u ∧ ReadsAt s (ptr+L) us

theorem reads_frame (s t : State w) (ptr : ℕ) (xs : List (DNARead L))
    (h : ReadsAt s ptr xs)
    (hf : ∀ i<L*xs.length,t.mem (encode w (ptr+i))=s.mem (encode w (ptr+i))) :
    ReadsAt t ptr xs := by
  induction xs generalizing ptr with
  | nil => trivial
  | cons u us ih =>
    refine ⟨?_,?_⟩
    · intro i
      rw [hf _ (by have := i.isLt; simp only [List.length_cons,Nat.mul_succ]; omega)]
      exact h.1 i
    · apply ih (ptr+L) h.2
      intro i hi
      rw [show ptr+L+i=ptr+(L+i) by omega]
      apply hf
      simp only [List.length_cons,Nat.mul_succ]
      omega

def records (d : Dictionary) (xs : List (DNARead L)) : List (ℕ×(DNARead L×Entry)) :=
  xs.filterMap (fun u => (lookup d.root (readWord u)).map (fun e=>(e.id,(u,e))))

def code : Code := .loop 27 CleanRAMGraphGatherStep.body

set_option maxHeartbeats 1000000 in
theorem loop_runs (s : State w) (root ptr base lo hi alloc : ℕ)
    (d : Dictionary) (S : Finset ℕ) (a : Array (Option (DNARead L×Entry)))
    (xs : List (DNARead L))
    (hr : Ready s root ptr base L xs.length) (hL : 1≤L)
    (hlo : lo≤ ptr) (hhi : ptr+L*xs.length≤ hi)
    (hinput : hi≤ base) (halloc : alloc≤ base)
    (hf : base+4*d.next<2^w) (ha : a.size=d.next)
    (hd : DictAt s root 0 alloc d S) (hvalid : d.Valid)
    (hall : ∀ u∈xs,∃ e,lookup d.root (readWord u)=some e)
    (hu : ReadsAt s ptr xs) (hm : CellsAt s lo hi base a) :
    ∃ t k,Runs code s t k ∧ k≤(13*L+93)*xs.length+1 ∧
      Ready t root (ptr+L*xs.length) base L 0 ∧ DictAt t root 0 alloc d S ∧
      CellsAt t lo hi base ((records d xs).foldl update a) ∧
      (∀ x,Outside x base (4*d.next) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  induction xs generalizing s ptr a with
  | nil =>
    exact ⟨s,1,Runs.done hr.countReg,by simp,by simpa using hr,hd,hm,fun _ _=>rfl,rfl⟩
  | cons u us ih =>
    have hs : ptr+L*us.length+L≤ hi := by simpa [Nat.mul_succ,Nat.add_assoc] using hhi
    obtain ⟨e,he⟩ := hall u (by simp)
    have hk : e.id< d.next := hvalid.1 _ _ he
    obtain ⟨v,j,hv,hj,hvr,hvd,hvc,hvf,hvb⟩ :=
      body_runs s root ptr base us.length lo hi alloc d S a u e hr hL hlo (by omega)
        hinput halloc (by rwa [ha]) (by omega) hd he hu.1 hm
    have hreads : ReadsAt v (ptr+L) us := by
      apply reads_frame s v _ _ hu.2
      intro i hi'
      apply hvf
      unfold Outside
      rw [encode_exact _ _ (by omega)]
      omega
    obtain ⟨t,k,ht,hk',htr,htd,htc,htf,htb⟩ :=
      ih v (ptr+L) (update a (e.id,(u,e))) hvr (by omega) (by omega)
        (by simpa using ha) hvd (fun u hu=>hall u (by simp [hu])) hreads hvc
    have hg : (s.get 27).val≠0 := by change regVal s 27≠0; rw [hr.countReg]; simp
    refine ⟨t,1+j+k,Runs.more hg hv ht,?_,?_,htd,?_,?_,htb.trans hvb⟩
    · simp only [List.length_cons,Nat.mul_succ]
      omega
    · convert htr using 1
      simp only [List.length_cons,Nat.mul_succ]
      omega
    · simpa [records,he] using htc
    · intro x hx
      rw [htf _ hx,hvf _ (by unfold Outside at *; omega)]

theorem ofFn_reads {A : ℕ} (s : State w) (ptr : ℕ) (x : Fin A → DNARead L)
    (h : ∀ i,ReadAt s (ptr+i.val*L) (x i)) :
    ReadsAt s ptr (List.ofFn x) := by
  induction A generalizing ptr with
  | zero => simp [ReadsAt]
  | succ A ih =>
    rw [List.ofFn_succ]
    refine ⟨?_,?_⟩
    · simpa using h 0
    · apply ih (ptr+L) (fun i=>x i.succ)
      intro i
      have he : ptr+i.succ.val*L=ptr+L+i.val*L := by simp [Nat.succ_mul]; omega
      rw [←he]
      exact h i.succ

theorem record_eq {A : ℕ} (d : Dictionary) (x : Fin A → DNARead L) :
    records d (List.ofFn x)=edgeRecords d x := rfl

#print axioms loop_runs
#print axioms ofFn_reads
end AssemblyP1.CleanRAMGraphGatherLoop
