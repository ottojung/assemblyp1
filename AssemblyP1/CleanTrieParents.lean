import AssemblyP1.CleanTrieTrace

/-! Reverse parent pointers and absence of children in the global
BFS trace. These are proof-only facts about the runtime rows. -/
namespace AssemblyP1.CleanTrieParents
open CleanFixedTrie CleanTrieFlatten CleanACBuild CleanTrieChildIndex CleanTrieTrace
variable {A : Type}

theorem expand_parent (xs : List (Job A)) (i next t : ℕ) (y : Job A)
    (hy : (expandLevel xs i next).2[t]?=some y) :
    ∃ k x, xs[k]?=some x ∧ y.parent=i+k ∧ y.tree=child x.tree y.last := by
  induction xs generalizing i next t with
  | nil => simp [expandLevel] at hy
  | cons j js ih =>
    change (children j i++(expandLevel js (i+1) (next+(children j i).length)).2)[t]?=some y at hy
    by_cases ht : t<(children j i).length
    · rw [List.getElem?_append_left ht] at hy
      have hm : y∈children j i := by
        obtain ⟨hh,he⟩ := List.getElem?_eq_some_iff.mp hy
        rw [←he]; exact List.getElem_mem hh
      have h := (children_mem_iff j i y).mp hm
      exact ⟨0,j,rfl,by simpa using h.2.1,h.1⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt ht)] at hy
      obtain ⟨k,x,hx,hp,he⟩ := ih (i+1) (next+(children j i).length)
        (t-(children j i).length) hy
      exact ⟨k+1,x,hx,by omega,he⟩

theorem trace_front_spec (fuel : ℕ) (xs : List (Job A)) (i d k : ℕ)
    (e : Trace A) (he : (traceFuel fuel xs i d)[k]?=some e)
    (hk : k<xs.length) :
    xs[k]?=some e.job ∧ e.depth=d := by
  have hn : xs.isEmpty=false := List.isEmpty_eq_false_iff.mpr (by
    intro h; subst xs; simp at hk)
  cases fuel with
  | zero => simp [traceFuel] at he
  | succ f =>
    simp only [traceFuel,hn,Bool.false_eq_true,ite_false] at he
    rw [List.getElem?_append_left (by simpa using hk)] at he
    have h := level_spec xs i (i+xs.length) d k e he
    exact ⟨h.1,h.2.2⟩

theorem trace_parent (fuel : ℕ) (xs : List (Job A)) (i d k : ℕ)
    (hf : weight xs≤fuel) (hx : ∀ j∈xs,nonempty j.tree)
    (e : Trace A) (he : (traceFuel fuel xs i d)[k]?=some e)
    (hk : xs.length≤k) :
    ∃ l u, e.job.parent=i+l ∧ l<k ∧ (traceFuel fuel xs i d)[l]?=some u ∧
      e.job.tree=child u.job.tree e.job.last ∧ e.depth=u.depth+1 := by
  induction fuel generalizing xs i d k e with
  | zero => simp [traceFuel] at he
  | succ f ih =>
    have hn : xs≠[] := by
      intro h; subst xs; simp [traceFuel] at he
    have hn' := List.isEmpty_eq_false_iff.mpr hn
    let next := i+xs.length
    let p := expandLevel xs i next
    have hfw : weight p.2≤f := next_weight_lt i next f hf hn hx
    have hnx := expandNonempty xs i next
    simp only [traceFuel,hn',Bool.false_eq_true,ite_false] at he
    rw [List.getElem?_append_right (by simpa using hk),level_length] at he
    change (traceFuel f p.2 next (d+1))[k-xs.length]?=some e at he
    by_cases hfront : k-xs.length<p.2.length
    · obtain ⟨hejob,hed⟩ := trace_front_spec f p.2 next (d+1) (k-xs.length) e he hfront
      obtain ⟨l,x,hx',hp,ht⟩ := expand_parent xs i next (k-xs.length) e.job hejob
      have hl := (List.getElem?_eq_some_iff.mp hx').1
      obtain ⟨u,hu,huj,hud⟩ := trace_front (f+1) xs i d l hf hx x hx'
      exact ⟨l,u,hp,by omega,hu,by rw [huj]; exact ht,by omega⟩
    · obtain ⟨l,u,hp,hlt,hu,ht,hd⟩ :=
        ih p.2 next (d+1) (k-xs.length) hfw hnx e he (Nat.le_of_not_gt hfront)
      refine ⟨xs.length+l,u,by dsimp [next] at hp; omega,by omega,?_,ht,hd⟩
      simp only [traceFuel,hn',Bool.false_eq_true,ite_false]
      change (level xs i next d++traceFuel f p.2 next (d+1))[xs.length+l]?=some u
      rw [List.getElem?_append_right (by simp),level_length]
      simpa using hu

theorem trace_no_child (fuel : ℕ) (xs : List (Job A)) (i d k : ℕ)
    (e : Trace A) (he : (traceFuel fuel xs i d)[k]?=some e)
    (a : Letter) :
    e.row.1.child.get a=none ↔ ¬nonempty (child e.job.tree a) := by
  induction fuel generalizing xs i d k e with
  | zero => simp [traceFuel] at he
  | succ f ih =>
    have hn : xs.isEmpty=false := List.isEmpty_eq_false_iff.mpr (by
      intro h; subst xs; simp [traceFuel] at he)
    simp only [traceFuel,hn,Bool.false_eq_true,ite_false] at he
    by_cases hk : k<xs.length
    · rw [List.getElem?_append_left (by simpa using hk)] at he
      obtain ⟨hjob,hrow,_⟩ := level_spec xs i (i+xs.length) d k e he
      exact expand_no_child xs i (i+xs.length) k e.job hjob e.row hrow a
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hk),level_length] at he
      exact ih _ _ _ _ _ he

#print axioms expand_parent
#print axioms trace_parent
#print axioms trace_no_child
end AssemblyP1.CleanTrieParents
