import AssemblyP1.CleanFixedTrie

/-! Exact histogram invariant of the shared dictionary: each add updates
one terminal and one of its three counters, preserving every other word
and counter. The terminal IDs are consecutive and stable. -/
namespace AssemblyP1.CleanTrieHistogram
open CleanFixedTrie

def Entry.count (e : Entry) (b : Block) : ℕ :=
  match b with
  | .first => e.first
  | .second => e.second
  | .third => e.third

theorem bump_count (e : Entry) (b c : Block) :
    Entry.count (e.bump b) c=Entry.count e c+(if b=c then 1 else 0) := by
  cases b <;> cases c <;> rfl

def count (d : Dictionary) (b : Block) (w : List (Fin 4)) : ℕ :=
  ((lookup d.root w).map (fun e => Entry.count e b)).getD 0

theorem count_add (d : Dictionary) (b c : Block) (w v : List (Fin 4)) :
    count (d.add b w).1 c v=count d c v+(if b=c ∧ w=v then 1 else 0) := by
  by_cases hw : w=v
  · subst v
    unfold count
    rw [add_lookup]
    cases he : lookup d.root w with
    | none => cases b <;> cases c <;> simp [Entry.count,CleanFixedTrie.Entry.bump]
    | some e => simp [bump_count]
  · unfold count
    rw [add_other d b w v hw]
    simp [hw]

def foldBuild (xs : List (Block × List (Fin 4))) (d : Dictionary) : Dictionary :=
  xs.foldl (fun d e => (d.add e.1 e.2).1) d

def hits (xs : List (Block × List (Fin 4))) (b : Block) (w : List (Fin 4)) : ℕ :=
  xs.countP (fun e => decide (e.1=b ∧ e.2=w))

theorem fold_count (xs : List (Block × List (Fin 4))) (d : Dictionary)
    (b : Block) (w : List (Fin 4)) :
    count (foldBuild xs d) b w=count d b w+hits xs b w := by
  induction xs generalizing d with
  | nil => simp [foldBuild,hits]
  | cons x xs ih =>
    unfold foldBuild
    rw [List.foldl_cons]
    change count (foldBuild xs (d.add x.1 x.2).1) b w=_
    rw [ih,count_add]
    unfold hits
    rw [List.countP_cons]
    simp only [decide_eq_true_eq]
    omega

theorem build_count (xs : List (Block × List (Fin 4))) (b : Block) (w : List (Fin 4)) :
    count (build xs) b w=hits xs b w := by
  change count (foldBuild xs ⟨.empty,0⟩) b w=_
  rw [fold_count]
  simp [count]

/-- Every present word is observed in at least one block, and every
observed word is present. IDs are not allocated for absent words. -/
theorem add_present (d : Dictionary) (b : Block) (w v : List (Fin 4)) :
    (lookup (d.add b w).1.root v).isSome=true ↔
      w=v ∨ (lookup d.root v).isSome=true := by
  by_cases hw : w=v
  · subst v
    simp [add_lookup]
  · rw [add_other d b w v hw]
    simp [hw]

theorem fold_present (xs : List (Block × List (Fin 4))) (d : Dictionary)
    (w : List (Fin 4)) :
    (lookup (foldBuild xs d).root w).isSome=true ↔
      (∃ e∈xs,e.2=w) ∨ (lookup d.root w).isSome=true := by
  induction xs generalizing d with
  | nil => simp [foldBuild]
  | cons e xs ih =>
    change (lookup (foldBuild xs (d.add e.1 e.2).1).root w).isSome=true ↔ _
    rw [ih,add_present]
    simp only [List.mem_cons,exists_eq_or_imp]
    aesop

theorem build_present (xs : List (Block × List (Fin 4))) (w : List (Fin 4)) :
    (lookup (build xs).root w).isSome=true ↔ ∃ e∈xs,e.2=w := by
  change (lookup (foldBuild xs ⟨.empty,0⟩).root w).isSome=true ↔ _
  rw [fold_present]
  simp

theorem add_next (d : Dictionary) (b : Block) (w : List (Fin 4)) :
    (d.add b w).1.next=d.next+(if (lookup d.root w).isSome then 0 else 1) := by
  unfold Dictionary.add
  cases he : lookup d.root w <;> simp

theorem add_next_le (d : Dictionary) (b : Block) (w : List (Fin 4)) :
    (d.add b w).1.next≤ d.next+1 := by
  rw [add_next]
  split_ifs <;> omega

theorem fold_next_le (xs : List (Block × List (Fin 4))) (d : Dictionary) :
    (foldBuild xs d).next≤ d.next+xs.length := by
  induction xs generalizing d with
  | nil => simp [foldBuild]
  | cons e xs ih =>
    change (foldBuild xs (d.add e.1 e.2).1).next≤_
    have h := ih (d.add e.1 e.2).1
    have he := add_next_le d e.1 e.2
    simp only [List.length_cons]
    omega

theorem build_next_le (xs : List (Block × List (Fin 4))) :
    (build xs).next≤ xs.length := by
  exact (fold_next_le xs ⟨.empty,0⟩).trans (by simp)

#print axioms build_count
#print axioms build_present
#print axioms build_next_le
end AssemblyP1.CleanTrieHistogram
