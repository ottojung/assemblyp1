import AssemblyP1.CleanTrieParents

/-! Derive the entire indexed Aho–Corasick trie contract from concrete
breadth-first flattening. Path strings and trace entries occur only
in this proof; the materialized runtime rows store integer pointers. -/
namespace AssemblyP1.CleanTrieContract
open CleanFixedTrie CleanTrieFlatten CleanACBuild CleanACSemantics
open CleanTrieTrace CleanTrieParents
variable {A : Type}

def walk (r : Trie A) : List Letter → Trie A
  | [] => r
  | a::w => walk (child r a) w

theorem walk_append (r : Trie A) (u v : List Letter) :
    walk r (u++v)=walk (walk r u) v := by
  induction u generalizing r with
  | nil => rfl
  | cons a u ih => exact ih (child r a)

@[simp] theorem walk_empty (w : List Letter) : walk (.empty : Trie A) w=.empty := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem nonempty_iff (r : Trie A) : nonempty r ↔ r≠.empty := by
  cases r <;> simp [nonempty,nodeCount]

def Lang (r : Trie A) (w : List Letter) : Prop := nonempty (walk r w)

theorem lang_prefix_closed (r : Trie A) : PrefixClosed (Lang r) := by
  intro u v h
  unfold Lang at *
  rw [walk_append] at h
  by_contra h'
  have he : walk r u=.empty := by
    by_contra he
    exact h' ((nonempty_iff _).mpr he)
  rw [he,walk_empty] at h
  exact (nonempty_iff _).mp h rfl

def trace (r : Trie A) : List (Trace A) :=
  traceFuel (nodeCount r) [⟨r,0,0⟩] 0 0

theorem trace_root_nonempty (r : Trie A) (hr : nonempty r) :
    ∀ j∈([⟨r,0,0⟩] : List (Job A)), nonempty j.tree := by
  intro j hj
  simp only [List.mem_singleton] at hj
  rw [hj]
  exact hr

theorem trace_len (r : Trie A) (hr : nonempty r) :
    (trace r).length=nodeCount r := by
  unfold trace
  rw [trace_length _ _ _ _ (by simp) (trace_root_nonempty r hr)]
  simp

theorem trace_rows (r : Trie A) (hr : nonempty r) :
    (trace r).map Trace.row=flatten r := by
  have hn : nodeCount r≠0 := by unfold nonempty at hr; omega
  simp [trace,trace_map,flatten,hn]

/-- A proof-only path recovered from earlier parent pointers. -/
def path (xs : List (Trace A)) (i : ℕ) : List Letter :=
  if i=0 then [] else
    match xs[i]? with
    | none => []
    | some e =>
      if _h : e.job.parent < i then path xs e.job.parent++[e.job.last] else []
termination_by i

@[simp] theorem path_zero (xs : List (Trace A)) : path xs 0=[] := by
  rw [path]; simp

theorem path_step (xs : List (Trace A)) (i : ℕ) (e : Trace A)
    (he : xs[i]?=some e) (hp : e.job.parent < i) :
    path xs i=path xs e.job.parent++[e.job.last] := by
  rw [path]
  simp [show i≠0 by omega,he,hp]

theorem trace_entry (r : Trie A) (hr : nonempty r) (i : ℕ) (hi : i < nodeCount r) :
    ∃ e, (trace r)[i]?=some e := by
  have h : i<(trace r).length := by rw [trace_len r hr]; exact hi
  exact ⟨(trace r)[i],List.getElem?_eq_getElem h⟩

theorem entry_mem (r : Trie A) (i : ℕ) (e : Trace A)
    (he : (trace r)[i]?=some e) : e∈trace r := by
  obtain ⟨hi,h⟩ := List.getElem?_eq_some_iff.mp he
  rw [←h]
  exact List.getElem_mem hi

theorem entry_properties (r : Trie A) (hr : nonempty r) (i : ℕ) (e : Trace A)
    (he : (trace r)[i]?=some e) :
    nonempty e.job.tree ∧ e.row.1.parent=e.job.parent ∧
      e.row.1.last=e.job.last ∧ e.row.2=value e.job.tree := by
  have h := trace_members (nodeCount r) [⟨r,0,0⟩] 0 0
    (trace_root_nonempty r hr) e (entry_mem r i e he)
  exact ⟨h.1,h.2.2⟩

theorem entry_parent (r : Trie A) (hr : nonempty r) (i : ℕ) (e : Trace A)
    (he : (trace r)[i]?=some e) (hi : 0 < i) :
    ∃ u, e.job.parent < i ∧ (trace r)[e.job.parent]?=some u ∧
      e.job.tree=child u.job.tree e.job.last ∧ e.depth=u.depth+1 := by
  obtain ⟨l,u,hp,hlt,hu,ht,hd⟩ := trace_parent (nodeCount r) [⟨r,0,0⟩] 0 0 i
    (by simp) (trace_root_nonempty r hr) e he (by simp; omega)
  have h : e.job.parent=l := by simpa using hp
  rw [h]
  exact ⟨u,hlt,hu,ht,hd⟩

/-- Each proof-level path has the original subtree and the BFS depth. -/
theorem entry_path (r : Trie A) (hr : nonempty r) (i : ℕ) (e : Trace A)
    (he : (trace r)[i]?=some e) :
    walk r (path (trace r) i)=e.job.tree ∧ (path (trace r) i).length=e.depth := by
  induction i using Nat.strong_induction_on generalizing e with
  | h i ih =>
    by_cases hi : i=0
    · subst i
      have h := trace_front_spec (nodeCount r) [⟨r,0,0⟩] 0 0 0 e he (by simp)
      have hj : (⟨r,0,0⟩ : Job A)=e.job := Option.some.inj h.1
      rw [←hj,h.2,path_zero]
      exact ⟨rfl,rfl⟩
    · obtain ⟨u,hp,hu,ht,hd⟩ := entry_parent r hr i e he (Nat.pos_of_ne_zero hi)
      obtain ⟨hw,hl⟩ := ih e.job.parent hp u hu
      rw [path_step _ _ _ he hp,walk_append,hw,ht,List.length_append,hl,hd]
      exact ⟨rfl,rfl⟩

def flatNodes (r : Trie A) (i : ℕ) : Node :=
  ((flatten r).toArray[i]!).1

def flatTerminal (r : Trie A) : Array (Option A) :=
  (flatten r).toArray.map Prod.snd

theorem row_at (r : Trie A) (hr : nonempty r) (i : ℕ) (e : Trace A)
    (he : (trace r)[i]?=some e) :
    (flatten r).toArray[i]! =e.row := by
  have h := congrArg (fun xs : List (Node × Option A) => xs[i]?) (trace_rows r hr)
  rw [List.getElem?_map,he] at h
  have hs : (flatten r).toArray[i]?=some e.row := by
    rw [List.getElem?_toArray]
    exact h.symm
  obtain ⟨hi,hrow⟩ := List.getElem?_eq_some_iff.mp (by simpa using hs : (flatten r)[i]?=some e.row)
  rw [getElem!_pos _ i (by simp; omega),List.getElem_toArray]
  exact hrow

theorem flatNodes_eq (r : Trie A) (hr : nonempty r) (i : ℕ) (e : Trace A)
    (he : (trace r)[i]?=some e) : flatNodes r i=e.row.1 :=
  congrArg Prod.fst (row_at r hr i e he)

/-- The materialized trie itself meets every semantic requirement of
the previously verified breadth-first AC row builder. -/
theorem trieContract (r : Trie A) (hr : nonempty r) :
    TrieContract (nodeCount r) (flatNodes r) (Lang r) (path (trace r)) := by
  refine ⟨hr,path_zero _,lang_prefix_closed r,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨e,he⟩ := trace_entry r hr i hi
    unfold Lang
    rw [(entry_path r hr i e he).1]
    exact (entry_properties r hr i e he).1
  · intro i j hi hj hd
    obtain ⟨e,he⟩ := trace_entry r hr i hi
    obtain ⟨f,hf⟩ := trace_entry r hr j hj
    have hdepth := trace_sorted (nodeCount r) [⟨r,0,0⟩] 0 0 (trace_root_nonempty r hr)
    change (trace r).Pairwise _ at hdepth
    rw [List.pairwise_iff_getElem] at hdepth
    obtain ⟨hi',he'⟩ := List.getElem?_eq_some_iff.mp he
    obtain ⟨hj',hf'⟩ := List.getElem?_eq_some_iff.mp hf
    rw [(entry_path r hr i e he).2,(entry_path r hr j f hf).2] at hd
    by_contra! hle
    rcases Nat.eq_or_lt_of_le hle with heq|hlt
    · subst j
      have h := Option.some.inj (he.symm.trans hf)
      have hdf : e.depth=f.depth := congrArg Trace.depth h
      omega
    · have h := hdepth j i hj' hi' hlt
      rw [hf',he'] at h
      omega
  · intro i hp hi
    obtain ⟨e,he⟩ := trace_entry r hr i hi
    obtain ⟨u,hlt,hu,ht,hd⟩ := entry_parent r hr i e he hp
    rw [flatNodes_eq r hr i e he,(entry_properties r hr i e he).2.1]
    exact hlt
  · intro i hp hi
    obtain ⟨e,he⟩ := trace_entry r hr i hi
    obtain ⟨u,hlt,hu,ht,hd⟩ := entry_parent r hr i e he hp
    rw [flatNodes_eq r hr i e he,(entry_properties r hr i e he).2.1,
      (entry_properties r hr i e he).2.2.1]
    exact path_step _ _ _ he hlt
  · intro i a j hi hc
    obtain ⟨e,he⟩ := trace_entry r hr i hi
    rw [flatNodes_eq r hr i e he] at hc
    obtain ⟨l,u,hj,hlt,hu,ht,hp,ha,hd⟩ := trace_child
      (nodeCount r) [⟨r,0,0⟩] 0 0 i (by simp) (trace_root_nonempty r hr) e he a j hc
    have hj' : j=l := by simpa using hj
    subst l
    obtain ⟨hjlt,_⟩ := List.getElem?_eq_some_iff.mp hu
    change j < (trace r).length at hjlt
    rw [trace_len r hr] at hjlt
    have hp' : u.job.parent=i := by simpa using hp
    refine ⟨hjlt,?_⟩
    change (trace r)[j]?=some u at hu
    rw [path_step _ _ _ hu (by omega),hp',ha]
  · intro i a hi hc
    obtain ⟨e,he⟩ := trace_entry r hr i hi
    rw [flatNodes_eq r hr i e he] at hc
    have h := (trace_no_child (nodeCount r) [⟨r,0,0⟩] 0 0 i e he a).mp hc
    unfold Lang
    rw [walk_append,(entry_path r hr i e he).1]
    exact h

theorem lookup_walk (r : Trie A) (w : List Letter) :
    lookup r w=value (walk r w) := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih => exact ih (child r a)

theorem flatTerminal_eq (r : Trie A) (hr : nonempty r) (i : ℕ) (hi : i < nodeCount r) :
    (flatTerminal r)[i]! =lookup r (path (trace r) i) := by
  obtain ⟨e,he⟩ := trace_entry r hr i hi
  have hlt : i<(flatten r).toArray.size := by simpa [flatten_count] using hi
  unfold flatTerminal
  rw [getElem!_pos _ i (by simpa using hlt),Array.getElem_map,←getElem!_pos (flatten r).toArray i hlt,
    row_at r hr i e he,(entry_properties r hr i e he).2.2.2,lookup_walk,
    (entry_path r hr i e he).1]

#print axioms trieContract
#print axioms flatTerminal_eq
end AssemblyP1.CleanTrieContract
