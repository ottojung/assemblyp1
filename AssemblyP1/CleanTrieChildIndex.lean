import AssemblyP1.CleanTrieFlatten

/-! Local certificates for BFS materialization. The runtime child IDs
refer to jobs in the next-level queue, not to strings or suffix tests. -/
namespace AssemblyP1.CleanTrieChildIndex
open CleanFixedTrie CleanTrieFlatten CleanACBuild

variable {A : Type}

theorem oneChild_mem_iff (r : Trie A) (i : ℕ) (a : Letter) (x : Job A) :
    x ∈ oneChild r i a ↔
      x.tree=child r a ∧ x.parent=i ∧ x.last=a ∧ nonempty (child r a) := by
  unfold oneChild
  cases h : child r a with
  | empty => simp [nonempty,nodeCount]
  | node v c0 c1 c2 c3 =>
    cases x
    simp [nonempty,nodeCount,Job.mk.injEq]

theorem children_mem_iff (j : Job A) (i : ℕ) (x : Job A) :
    x ∈ children j i ↔
      x.tree=child j.tree x.last ∧ x.parent=i ∧ nonempty (child j.tree x.last) := by
  constructor
  · intro h
    simp only [children,List.mem_append,oneChild_mem_iff] at h
    rcases h with ((⟨ht,hp,ha,hn⟩|⟨ht,hp,ha,hn⟩)|⟨ht,hp,ha,hn⟩)|⟨ht,hp,ha,hn⟩ <;>
      exact ⟨by simpa [ha] using ht,hp,by simpa [ha] using hn⟩
  · intro ⟨ht,hp,hn⟩
    have hmem := (oneChild_mem_iff j.tree i x.last x).mpr ⟨ht,hp,rfl,hn⟩
    have ha : x.last=0 ∨ x.last=1 ∨ x.last=2 ∨ x.last=3 := by
      have h := x.last.isLt
      interval_cases hv : x.last.val
      · exact Or.inl (Fin.ext hv)
      · exact Or.inr (Or.inl (Fin.ext hv))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext hv)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext hv)))
    simp only [children,List.mem_append]
    rcases ha with h|h|h|h
    · exact Or.inl (Or.inl (Or.inl (h ▸ hmem)))
    · exact Or.inl (Or.inl (Or.inr (h ▸ hmem)))
    · exact Or.inl (Or.inr (h ▸ hmem))
    · exact Or.inr (h ▸ hmem)

theorem child_exists (j : Job A) (i : ℕ) (a : Letter) :
    (∃ x ∈ children j i, x.last=a) ↔ nonempty (child j.tree a) := by
  constructor
  · rintro ⟨x,hx,he⟩
    simpa [he] using (children_mem_iff j i x).mp hx |>.2.2
  · intro h
    let x : Job A := ⟨child j.tree a,i,a⟩
    exact ⟨x,(children_mem_iff j i x).mpr ⟨rfl,rfl,h⟩,rfl⟩

theorem row_child_none (j : Job A) (i next : ℕ) (a : Letter) :
    (row j i next).1.child.get a=none ↔ ¬nonempty (child j.tree a) := by
  simp only [row,Quad.get_tabulate,Option.map_eq_none_iff,List.findIdx?_eq_none_iff]
  rw [←child_exists j i a]
  simp

theorem row_child_some (j : Job A) (i next : ℕ) (a : Letter) (k : ℕ)
    (h : (row j i next).1.child.get a=some k) :
    ∃ t, k=next+t ∧ ∃ x, (children j i)[t]?=some x ∧
      x.tree=child j.tree a ∧ x.parent=i ∧ x.last=a ∧ nonempty x.tree := by
  simp only [row,Quad.get_tabulate] at h
  cases he : (children j i).findIdx? (fun x => x.last=a) with
  | none => simp [he] at h
  | some t =>
    simp [he] at h
    obtain ⟨ht,hp,_⟩ := List.findIdx?_eq_some_iff_getElem.mp he
    let x := (children j i)[t]
    have hx : x ∈ children j i := List.getElem_mem ht
    have hlast : x.last=a := of_decide_eq_true hp
    have hv := (children_mem_iff j i x).mp hx
    refine ⟨t,h.symm,x, List.getElem?_eq_getElem ht,?_,hv.2.1,hlast,?_⟩
    · simpa [hlast] using hv.1
    · rw [hv.1]
      exact hv.2.2

/-- All row payloads and parent/last fields correspond to the job at the
same index in its level. -/
theorem expand_row (xs : List (Job A)) (i next k : ℕ) (x : Job A)
    (hx : xs[k]?=some x) :
    ∃ r, (expandLevel xs i next).1[k]?=some r ∧
      r.1.parent=x.parent ∧ r.1.last=x.last ∧ r.2=value x.tree := by
  induction xs generalizing i next k with
  | nil => simp at hx
  | cons j js ih =>
    cases k with
    | zero =>
      simp at hx
      subst x
      exact ⟨row j i next,rfl,rfl,rfl,rfl⟩
    | succ k =>
      simp at hx
      obtain ⟨r,hr,hp,ha,hv⟩ := ih (i+1) (next+(children j i).length) k hx
      exact ⟨r,hr,hp,ha,hv⟩

/-- Every child pointer of a row targets an actual job in the next
level. Offsets are relative to the whole concatenated child queue. -/
theorem expand_child (xs : List (Job A)) (i next k : ℕ) (x : Job A)
    (hx : xs[k]?=some x) (r : Node × Option A)
    (hr : (expandLevel xs i next).1[k]?=some r)
    (a : Letter) (target : ℕ) (hc : r.1.child.get a=some target) :
    ∃ t y, target=next+t ∧ (expandLevel xs i next).2[t]?=some y ∧
      y.tree=child x.tree a ∧ y.parent=i+k ∧ y.last=a ∧ nonempty y.tree := by
  induction xs generalizing i next k with
  | nil => simp at hx
  | cons j js ih =>
    cases k with
    | zero =>
      simp at hx
      subst x
      change some (row j i next)=some r at hr
      have he := Option.some.inj hr
      subst r
      obtain ⟨t,ht,y,hy,htree,hpar,ha,hn⟩ := row_child_some j i next a target hc
      obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp hy
      refine ⟨t,y,ht,?_,htree,by simpa using hpar,ha,hn⟩
      change (children j i++(expandLevel js (i+1) (next+(children j i).length)).2)[t]?=some y
      rw [List.getElem?_append_left hlt]
      exact hy
    | succ k =>
      simp at hx
      change (expandLevel js (i+1) (next+(children j i).length)).1[k]?=some r at hr
      obtain ⟨t,y,ht,hy,htree,hpar,ha,hn⟩ :=
        ih (i+1) (next+(children j i).length) k hx hr
      refine ⟨(children j i).length+t,y,by omega,?_,htree,by omega,ha,hn⟩
      change (children j i++(expandLevel js (i+1) (next+(children j i).length)).2)[(children j i).length+t]?=some y
      rw [List.getElem?_append_right (by omega)]
      simpa using hy

theorem expand_no_child (xs : List (Job A)) (i next k : ℕ) (x : Job A)
    (hx : xs[k]?=some x) (r : Node × Option A)
    (hr : (expandLevel xs i next).1[k]?=some r) (a : Letter) :
    r.1.child.get a=none ↔ ¬nonempty (child x.tree a) := by
  induction xs generalizing i next k with
  | nil => simp at hx
  | cons j js ih =>
    cases k with
    | zero =>
      simp at hx
      subst x
      change some (row j i next)=some r at hr
      have he := Option.some.inj hr
      subst r
      exact row_child_none j i next a
    | succ k =>
      simp at hx
      exact ih (i+1) (next+(children j i).length) k hx hr

#print axioms children_mem_iff
#print axioms row_child_some
#print axioms expand_child
#print axioms expand_no_child
end AssemblyP1.CleanTrieChildIndex
