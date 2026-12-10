import AssemblyP1.CleanTrieChildIndex

/-! Proof-only trace of BFS levels. Runtime flattening contains no
depth labels, subtree copies or path strings. The trace records the
original subtree for every indexed row and its depth. -/
namespace AssemblyP1.CleanTrieTrace
open CleanFixedTrie CleanTrieFlatten CleanACBuild CleanTrieChildIndex

variable {A : Type}

structure Trace (A : Type) where
  job : Job A
  row : Node × Option A
  depth : ℕ

def level (xs : List (Job A)) (i next d : ℕ) : List (Trace A) :=
  (xs.zip (expandLevel xs i next).1).map (fun (x,r) => ⟨x,r,d⟩)

@[simp] theorem level_length (xs : List (Job A)) (i next d : ℕ) :
    (level xs i next d).length=xs.length := by
  simp [level,List.length_zip,expandLength]

theorem level_map_row (xs : List (Job A)) (i next d : ℕ) :
    (level xs i next d).map Trace.row=(expandLevel xs i next).1 := by
  change (List.map Trace.row (List.map _ (xs.zip _)))=_
  rw [List.map_map]
  exact List.map_snd_zip (by rw [expandLength])

theorem level_map_job (xs : List (Job A)) (i next d : ℕ) :
    (level xs i next d).map Trace.job=xs := by
  change (List.map Trace.job (List.map _ (xs.zip _)))=_
  rw [List.map_map]
  exact List.map_fst_zip (by rw [expandLength])

theorem level_spec (xs : List (Job A)) (i next d k : ℕ) (e : Trace A)
    (he : (level xs i next d)[k]?=some e) :
    xs[k]?=some e.job ∧ (expandLevel xs i next).1[k]?=some e.row ∧ e.depth=d := by
  obtain ⟨hk,he'⟩ := List.getElem?_eq_some_iff.mp he
  have hx : k<xs.length := by simpa using hk
  have hr : k<(expandLevel xs i next).1.length := by simpa [expandLength] using hx
  have hz : k<(xs.zip (expandLevel xs i next).1).length := by
    simpa [List.length_zip,expandLength] using hx
  have heq : (⟨xs[k],(expandLevel xs i next).1[k],d⟩ : Trace A)=e := by
    simpa [level,List.getElem_zip] using he'
  rw [←heq]
  exact ⟨List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hr,rfl⟩

theorem level_get (xs : List (Job A)) (i next d k : ℕ) (x : Job A)
    (hx : xs[k]?=some x) : ∃ e, (level xs i next d)[k]?=some e ∧ e.job=x := by
  obtain ⟨hk,hx'⟩ := List.getElem?_eq_some_iff.mp hx
  have hl : k<(level xs i next d).length := by simpa using hk
  let e := (level xs i next d)[k]
  have he : (level xs i next d)[k]?=some e := List.getElem?_eq_getElem hl
  have h := (level_spec xs i next d k e he).1
  exact ⟨e,he,Option.some.inj (h.symm.trans hx)⟩

def traceFuel : ℕ → List (Job A) → ℕ → ℕ → List (Trace A)
  | 0,_,_,_ => []
  | f+1,xs,i,d =>
    if xs.isEmpty then [] else
      let next := i+xs.length
      let p := expandLevel xs i next
      level xs i next d++traceFuel f p.2 next (d+1)

theorem trace_map (fuel : ℕ) (xs : List (Job A)) (i d : ℕ) :
    (traceFuel fuel xs i d).map Trace.row=flattenFuel fuel xs i := by
  induction fuel generalizing xs i d with
  | zero => rfl
  | succ f ih =>
    simp only [traceFuel,flattenFuel]
    split <;> simp [level_map_row,ih]

theorem trace_length (fuel : ℕ) (xs : List (Job A)) (i d : ℕ)
    (hf : weight xs≤fuel) (hx : ∀ j∈xs,nonempty j.tree) :
    (traceFuel fuel xs i d).length=weight xs := by
  rw [←List.length_map (f := Trace.row),trace_map]
  exact flattenLength fuel xs i hf hx

theorem nonempty_le_weight (xs : List (Job A)) (hx : ∀ j∈xs,nonempty j.tree) :
    xs.length≤weight xs := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    have hj := hx j List.mem_cons_self
    have hs := ih (fun j h => hx j (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,weight_cons,nonempty] at *
    omega

theorem next_weight_lt {xs : List (Job A)} (i next fuel : ℕ)
    (hf : weight xs≤fuel+1) (hn : xs≠[]) (hx : ∀ j∈xs,nonempty j.tree) :
    weight (expandLevel xs i next).2≤fuel := by
  have h := expandWeight xs i next hx
  have hl : 0<xs.length := by cases xs <;> simp_all
  omega

/-- The first level of a sufficient-fuel trace is exactly the input
queue, at the same indices. -/
theorem trace_front (fuel : ℕ) (xs : List (Job A)) (i d k : ℕ)
    (hf : weight xs≤fuel) (hx : ∀ j∈xs,nonempty j.tree)
    (x : Job A) (h : xs[k]?=some x) :
    ∃ e, (traceFuel fuel xs i d)[k]?=some e ∧ e.job=x ∧ e.depth=d := by
  obtain ⟨hk,_⟩ := List.getElem?_eq_some_iff.mp h
  have hn : xs.isEmpty=false := List.isEmpty_eq_false_iff.mpr (by
    intro he; subst xs; simp at hk)
  have hlen := nonempty_le_weight xs hx
  cases fuel with
  | zero => omega
  | succ f =>
    obtain ⟨e,he,hjob⟩ := level_get xs i (i+xs.length) d k x h
    have hd := (level_spec xs i _ d k e he).2.2
    refine ⟨e,?_,hjob,hd⟩
    simp only [traceFuel,hn,Bool.false_eq_true,ite_false]
    rw [List.getElem?_append_left (by simpa using hk)]
    exact he

/-- All trace entries are real nonempty trie nodes, and no later
level contains a smaller depth. -/
theorem trace_members (fuel : ℕ) (xs : List (Job A)) (i d : ℕ)
    (hx : ∀ j∈xs,nonempty j.tree) :
    ∀ e∈traceFuel fuel xs i d, nonempty e.job.tree ∧ d≤e.depth ∧
      e.row.1.parent=e.job.parent ∧ e.row.1.last=e.job.last ∧ e.row.2=value e.job.tree := by
  induction fuel generalizing xs i d with
  | zero => simp [traceFuel]
  | succ f ih =>
    intro e he
    simp only [traceFuel] at he
    split at he
    · simp at he
    · rw [List.mem_append] at he
      rcases he with h|h
      · obtain ⟨k,hk,hget⟩ := List.mem_iff_getElem.mp h
        have he' : (level xs i (i+xs.length) d)[k]?=some e :=
          (List.getElem?_eq_some_iff.mpr ⟨hk,hget⟩)
        obtain ⟨hj,hr,hd⟩ := level_spec xs i _ d k e he'
        obtain ⟨r,hr',hp,ha,hv⟩ := expand_row xs i _ k e.job hj
        have hrow := Option.some.inj (hr.symm.trans hr')
        have hmem : e.job∈xs := by
          obtain ⟨hk,hk'⟩ := List.getElem?_eq_some_iff.mp hj
          rw [←hk']
          exact List.getElem_mem hk
        exact ⟨hx _ hmem,by omega,hrow ▸ hp,hrow ▸ ha,hrow ▸ hv⟩
      · obtain ⟨h1,h2,h3,h4,h5⟩ := ih _ _ _ (expandNonempty xs i _) e h
        exact ⟨h1,by omega,h3,h4,h5⟩

theorem trace_sorted (fuel : ℕ) (xs : List (Job A)) (i d : ℕ)
    (hx : ∀ j∈xs,nonempty j.tree) :
    (traceFuel fuel xs i d).Pairwise (fun a b => a.depth≤b.depth) := by
  induction fuel generalizing xs i d with
  | zero => simp [traceFuel]
  | succ f ih =>
    simp only [traceFuel]
    split
    · simp
    · rw [List.pairwise_append]
      have depth_eq : ∀ e∈level xs i (i+xs.length) d,e.depth=d := by
        intro e he
        obtain ⟨k,hk,hget⟩ := List.mem_iff_getElem.mp he
        exact (level_spec xs i _ d k e (List.getElem?_eq_some_iff.mpr ⟨hk,hget⟩)).2.2
      refine ⟨?_,ih _ _ _ (expandNonempty xs i _),?_⟩
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        rw [depth_eq _ (List.getElem_mem ha),depth_eq _ (List.getElem_mem hb)]
      · intro a ha b hb
        rw [depth_eq a ha]
        have h := (trace_members f _ _ _ (expandNonempty xs i _) b hb).2.1
        omega

/-- Every materialized child pointer refers to a later, correct row in
the full trace, not just a queue entry. -/
theorem trace_child (fuel : ℕ) (xs : List (Job A)) (i d k : ℕ)
    (hf : weight xs≤fuel) (hx : ∀ j∈xs,nonempty j.tree)
    (e : Trace A) (he : (traceFuel fuel xs i d)[k]?=some e)
    (a : Letter) (target : ℕ) (hc : e.row.1.child.get a=some target) :
    ∃ l u, target=i+l ∧ k<l ∧ (traceFuel fuel xs i d)[l]?=some u ∧
      u.job.tree=child e.job.tree a ∧ u.job.parent=i+k ∧ u.job.last=a ∧ u.depth=e.depth+1 := by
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
    change (if xs.isEmpty then [] else
      level xs i next d++traceFuel f p.2 next (d+1))[k]?=some e at he
    simp only [hn',Bool.false_eq_true,ite_false] at he
    by_cases hk : k<xs.length
    · have hl : k<(level xs i next d).length := by simpa using hk
      rw [List.getElem?_append_left hl] at he
      obtain ⟨hjob,hrow,hdep⟩ := level_spec xs i next d k e he
      obtain ⟨t,y,ht,hy,htree,hpar,ha,hyne⟩ :=
        expand_child xs i next k e.job hjob e.row hrow a target hc
      obtain ⟨u,hu,huj,hud⟩ := trace_front f p.2 next (d+1) t hfw hnx y hy
      refine ⟨xs.length+t,u,by dsimp [next] at ht; omega,by omega,?_,?_,?_,?_,by omega⟩
      · simp only [traceFuel,hn',Bool.false_eq_true,ite_false]
        change (level xs i next d++traceFuel f p.2 next (d+1))[xs.length+t]?=some u
        rw [List.getElem?_append_right (by simp),level_length]
        simpa using hu
      · rw [huj]; exact htree
      · rw [huj]; exact hpar
      · rw [huj]; exact ha
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hk),level_length] at he
      obtain ⟨t,u,ht,hlt,hu,htree,hpar,ha,hdepth⟩ :=
        ih p.2 next (d+1) (k-xs.length) hfw hnx e he hc
      refine ⟨xs.length+t,u,by dsimp [next] at ht; omega,by omega,?_,htree,?_,ha,hdepth⟩
      · simp only [traceFuel,hn',Bool.false_eq_true,ite_false]
        change (level xs i next d++traceFuel f p.2 next (d+1))[xs.length+t]?=some u
        rw [List.getElem?_append_right (by simp),level_length]
        simpa using hu
      · dsimp [next] at hpar
        omega

#print axioms trace_map
#print axioms trace_front
#print axioms trace_sorted
#print axioms trace_child
end AssemblyP1.CleanTrieTrace
