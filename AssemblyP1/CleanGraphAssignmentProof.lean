import AssemblyP1.CleanGraphAssignment

/-! Completeness of the concrete shared representative fold. The proof
uses the actual markChain recursion and the disjointness/length facts
already established for forward seed walks. -/
set_option autoImplicit false
namespace AssemblyP1.CleanGraphAssignmentProof
open SourceFaithfulIs ResearchQuestions
open CleanObservedGraph CleanArrayPropagation CleanGraphAssignment
variable {L K : ℕ} (arcs : Array (Arc L K))

abbrev Idx := Fin arcs.size
abbrev Table := Array (Option (Idx arcs))

def Seed (j : Idx arcs) : Prop :=
  (isSeedArr arcs).getD j.val false=true

def Walk (n : ℕ) (j : Idx arcs) : Option (Idx arcs) :=
  succWalkArr arcs n (some j)

def Uniqueness : Prop :=
  ∀ j₁ j₂ : Idx arcs, ∀ n₁ n₂ : ℕ, ∀ i : Idx arcs,
    Seed arcs j₁ → Seed arcs j₂ →
    Walk arcs n₁ j₁=some i → Walk arcs n₂ j₂=some i →
    j₁=j₂ ∧ n₁=n₂

def Sound (r : Table arcs) : Prop :=
  ∀ i j : Idx arcs,r.getD i.val none=some j →
    Seed arcs j ∧ ∃ n,Walk arcs n j=some i

def Before (r : Table arcs) (s : Idx arcs) (d : ℕ) : Prop :=
  ∀ i : Idx arcs,r.getD i.val none=some s →
    ∃ k<d,Walk arcs k s=some i

theorem stepSucc_getD (i : Idx arcs) :
    stepSuccArr arcs (some i) = (succArr arcs).getD i.val none := by
  unfold stepSuccArr
  rw [getD_eq_getElem,Array.getElem?_eq_getElem
    (by rw [succArr_size]; exact i.isLt)]
  rfl

theorem walk_add (a b : ℕ) (x : Option (Idx arcs)) :
    succWalkArr arcs (a+b) x = succWalkArr arcs b (succWalkArr arcs a x) := by
  induction a generalizing x with
  | zero => simp [succWalkArr]
  | succ a ih =>
    rw [Nat.succ_add,succWalkArr_succ,succWalkArr_succ,ih]

theorem walk_succ (d : ℕ) (s : Idx arcs) :
    Walk arcs (d+1) s = stepSuccArr arcs (Walk arcs d s) := by
  unfold Walk
  rw [walk_add]
  rfl

theorem walk_after_none (d n : ℕ) (s : Idx arcs)
    (h : Walk arcs d s=none) (hle : d≤n) : Walk arcs n s=none := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold Walk at h ⊢
  rw [walk_add,h,succWalkArr_none]

/-- A mark operation never changes an assigned entry, even without any
graph assumptions. Every newly assigned entry receives its label s. -/
theorem mark_frame (succ : Array (Option (Idx arcs))) (fuel : ℕ)
    (x : Option (Idx arcs)) (s : Idx arcs) (r : Table arcs)
    (hsize : r.size=arcs.size) :
    let t := (markChain arcs succ fuel x s r).1
    (∀ i j : Idx arcs,r.getD i.val none=some j → t.getD i.val none=some j) ∧
    (∀ i j : Idx arcs,t.getD i.val none=some j →
      r.getD i.val none=some j ∨ j=s) := by
  induction fuel generalizing x r with
  | zero => exact ⟨fun _ _ h => h,fun _ _ h => Or.inl h⟩
  | succ f ih =>
    cases x with
    | none => exact ⟨fun _ _ h => h,fun _ _ h => Or.inl h⟩
    | some p =>
      cases hp : r.getD p.val none with
      | some j =>
        simp only [markChain,hp]
        exact ⟨fun _ _ h => h,fun _ _ h => Or.inl h⟩
      | none =>
        simp only [markChain,hp]
        let r' := r.setIfInBounds p.val (some s)
        have hsize' : r'.size=arcs.size := by simp [r',hsize]
        have hget (i : Idx arcs) : r'.getD i.val none =
            if p.val=i.val then some s else r.getD i.val none :=
          getD_setIfInBounds r p.val i.val (some s) (by rw [hsize]; exact p.isLt)
        have h := ih (succ.getD p.val none) r' hsize'
        refine ⟨?_,?_⟩
        · intro i j hi
          apply h.1
          rw [hget]
          by_cases he : p.val=i.val
          · have heq : p=i := Fin.ext he
            subst i
            rw [hp] at hi
            contradiction
          · rwa [ite_eq_right he]
        · intro i j hj
          rcases h.2 i j hj with hj'|hj'
          · rw [hget] at hj'
            split at hj'
            · exact Or.inr (Option.some.inj hj').symm
            · exact Or.inl hj'
          · exact Or.inr hj'

/-- The actual chain recursion covers every path position within its fuel,
while preserving soundness. The Before invariant prevents premature
termination on an already marked state of the current chain. -/
theorem mark_progress (fuel d : ℕ) (x : Option (Idx arcs))
    (s : Idx arcs) (r : Table arcs)
    (hsize : r.size=arcs.size) (hs : Seed arcs s)
    (hu : Uniqueness arcs) (hsound : Sound arcs r)
    (hb : Before arcs r s d) (hx : Walk arcs d s=x) :
    let t := (markChain arcs (succArr arcs) fuel x s r).1
    Sound arcs t ∧
    ∀ i : Idx arcs,∀ n : ℕ,d≤n → n<d+fuel →
      Walk arcs n s=some i → t.getD i.val none=some s := by
  induction fuel generalizing d x r with
  | zero =>
    refine ⟨hsound,?_⟩
    intro i n hdn hn _
    omega
  | succ f ih =>
    cases x with
    | none =>
      refine ⟨hsound,?_⟩
      intro i n hdn hn hwalk
      rw [walk_after_none arcs d n s hx hdn] at hwalk
      contradiction
    | some p =>
      have hp : r.getD p.val none=none := by
        cases he : r.getD p.val none with
        | none => rfl
        | some j =>
          obtain ⟨hj,k,hk⟩ := hsound p j he
          have hjs := (hu j s k d p hj hs hk hx).1
          subst j
          obtain ⟨k',hkd,hk'⟩ := hb p he
          have hh := (hu s s k' d p hs hs hk' hx).2
          omega
      simp only [markChain,hp]
      let r' := r.setIfInBounds p.val (some s)
      have hsize' : r'.size=arcs.size := by simp [r',hsize]
      have hget (i : Idx arcs) : r'.getD i.val none =
          if p.val=i.val then some s else r.getD i.val none :=
        getD_setIfInBounds r p.val i.val (some s) (by rw [hsize]; exact p.isLt)
      have hsound' : Sound arcs r' := by
        intro i j hj
        rw [hget] at hj
        split at hj
        · rename_i he
          have hi : p=i := Fin.ext he
          have hj' : s=j := Option.some.inj hj
          subst i
          subst j
          exact ⟨hs,d,hx⟩
        · exact hsound i j hj
      have hb' : Before arcs r' s (d+1) := by
        intro i hi
        rw [hget] at hi
        split at hi
        · rename_i he
          have heq : p=i := Fin.ext he
          subst i
          exact ⟨d,by omega,hx⟩
        · obtain ⟨k,hkd,hk⟩ := hb i hi
          exact ⟨k,by omega,hk⟩
      have hx' : Walk arcs (d+1) s=(succArr arcs).getD p.val none := by
        rw [walk_succ,hx,stepSucc_getD]
      have h := ih (d+1) ((succArr arcs).getD p.val none) r'
        hsize' hsound' hb' hx'
      refine ⟨h.1,?_⟩
      intro i n hdn hn hw
      by_cases he : n=d
      · subst n
        have heq := Option.some.inj (hx.symm.trans hw)
        subst i
        have hcurrent : r'.getD p.val none=some s := by rw [hget,ite_eq_left rfl]
        exact (mark_frame arcs (succArr arcs) f
          ((succArr arcs).getD p.val none) s r' hsize').1 p s hcurrent
      · exact h.2 i n (by omega) (by omega) hw

/-- The outer fold step is definitionally the one in assignReps. -/
def assignStep (acc : Table arcs × ℕ) (i : Idx arcs) : Table arcs × ℕ :=
  if (isSeedArr arcs).getD i.val false then
    let w := markChain arcs (succArr arcs) arcs.size (some i) i acc.1
    (w.1,acc.2+w.2)
  else acc

theorem step_progress (acc : Table arcs × ℕ) (j : Idx arcs)
    (hsize : acc.1.size=arcs.size) (hu : Uniqueness arcs)
    (hsound : Sound arcs acc.1)
    (hclear : ∀ i : Idx arcs,acc.1.getD i.val none≠some j) :
    let t := (assignStep arcs acc j).1
    t.size=arcs.size ∧ Sound arcs t ∧
    (∀ i k : Idx arcs,acc.1.getD i.val none=some k → t.getD i.val none=some k) ∧
    (∀ i k : Idx arcs,t.getD i.val none=some k →
      acc.1.getD i.val none=some k ∨ k=j) ∧
    (Seed arcs j → ∀ i : Idx arcs,∀ n : ℕ,n<arcs.size →
      Walk arcs n j=some i → t.getD i.val none=some j) := by
  by_cases hs : Seed arcs j
  · have hs' : (isSeedArr arcs).getD j.val false=true := hs
    simp only [assignStep,hs',ite_true]
    have hb : Before arcs acc.1 j 0 := by
      intro i hi
      exact False.elim (hclear i hi)
    have hm := mark_progress arcs arcs.size 0 (some j) j acc.1
      hsize hs hu hsound hb rfl
    have hf := mark_frame arcs (succArr arcs) arcs.size (some j) j acc.1 hsize
    refine ⟨(markChain_size arcs _ _ _ _ _).trans hsize,hm.1,hf.1,hf.2,?_⟩
    intro _ i n hn hw
    exact hm.2 i n (Nat.zero_le _) (by simpa using hn) hw
  · have hs' : (isSeedArr arcs).getD j.val false=false := by
      cases he : (isSeedArr arcs).getD j.val false
      · rfl
      · exact False.elim (hs he)
    simp only [assignStep,hs',Bool.false_eq_true,ite_false]
    exact ⟨hsize,hsound,fun _ _ h => h,fun _ _ h => Or.inl h,
      fun h => False.elim (hs h)⟩

/-- The actual outer fold covers all seeds in its remaining distinct list,
and preserves all previous labels. -/
theorem fold_progress (l : List (Idx arcs)) (acc : Table arcs × ℕ)
    (hn : l.Nodup) (hsize : acc.1.size=arcs.size)
    (hu : Uniqueness arcs) (hsound : Sound arcs acc.1)
    (hclear : ∀ j∈l,∀ i : Idx arcs,acc.1.getD i.val none≠some j) :
    let t := (l.foldl (assignStep arcs) acc).1
    Sound arcs t ∧
    (∀ i k : Idx arcs,acc.1.getD i.val none=some k → t.getD i.val none=some k) ∧
    (∀ j∈l,Seed arcs j → ∀ i : Idx arcs,∀ n : ℕ,n<arcs.size →
      Walk arcs n j=some i → t.getD i.val none=some j) := by
  induction l generalizing acc with
  | nil =>
    refine ⟨hsound,fun _ _ h => h,?_⟩
    simp
  | cons x xs ih =>
    have hnx := List.nodup_cons.mp hn
    have hl := step_progress arcs acc x hsize hu hsound (hclear x (by simp))
    let a' := assignStep arcs acc x
    have hc' : ∀ j∈xs,∀ i : Idx arcs,a'.1.getD i.val none≠some j := by
      intro j hj i hi
      rcases hl.2.2.2.1 i j hi with hprev|hnew
      · exact hclear j (List.mem_cons_of_mem _ hj) i hprev
      · rw [hnew] at hj
        exact hnx.1 hj
    have hr := ih a' hnx.2 hl.1 hl.2.1 hc'
    change Sound arcs (xs.foldl (assignStep arcs) a').1 ∧ _ ∧ _
    refine ⟨hr.1,?_,?_⟩
    · intro i k hk
      exact hr.2.1 i k (hl.2.2.1 i k hk)
    · intro j hj hs i n hbound hw
      rcases List.mem_cons.mp hj with rfl|hm
      · exact hr.2.1 i j (hl.2.2.2.2 hs i n hbound hw)
      · exact hr.2.2 j hm hs i n hbound hw

theorem coverage : AssignmentCoverage := by
  intro L K arcs hu hb j i n hs hw
  let a : Table arcs := Array.replicate arcs.size none
  have hnone : ∀ i : Idx arcs,a.getD i.val none=none := by
    intro i
    exact getD_replicate_none arcs arcs.size i.val
  have hsound : Sound arcs a := by
    intro i k hk
    rw [hnone] at hk
    contradiction
  have hclear : ∀ j∈List.finRange arcs.size,∀ i : Idx arcs,
      a.getD i.val none≠some j := by
    intro j _ i h
    rw [hnone] at h
    contradiction
  have hf := fold_progress arcs (List.finRange arcs.size) (a,0)
    (List.nodup_finRange arcs.size) (by simp [a]) hu hsound hclear
  change ((List.finRange arcs.size).foldl (assignStep arcs) (a,0)).1.getD i.val none=some j
  exact hf.2.2 j (List.mem_finRange j) hs i n (hb j i n hs hw) hw

#print axioms mark_frame
#print axioms mark_progress
#print axioms fold_progress
#print axioms coverage

end AssemblyP1.CleanGraphAssignmentProof
