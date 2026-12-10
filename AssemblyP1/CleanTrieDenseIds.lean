import AssemblyP1.CleanTrieHistogram

/-! The fixed-alphabet trie allocates consecutive IDs: besides injectivity
and boundedness, every allocated ID is occupied by a terminal. This is
needed for dense graph vertices, to rule out phantom isolated vertices. -/
namespace AssemblyP1.CleanTrieDenseIds
open CleanFixedTrie CleanTrieHistogram

def Dense (d : Dictionary) : Prop :=
  ∀ i, i < d.next → ∃ w e,lookup d.root w=some e ∧ e.id=i

theorem dense_empty : Dense ⟨.empty,0⟩ := by
  intro i hi
  change i<0 at hi
  omega

theorem dense_add (d : Dictionary) (b : Block) (w : List (Fin 4))
    (hd : Dense d) : Dense (d.add b w).1 := by
  intro i hi
  rw [add_next] at hi
  by_cases h : i < d.next
  · obtain ⟨v,e,he,hid⟩ := hd i h
    by_cases hw : w=v
    · subst v
      exact ⟨w,e.bump b,by rw [add_lookup,he];rfl,by simpa using hid⟩
    · exact ⟨v,e,by rw [add_other d b w v hw]; exact he,hid⟩
  · cases he : lookup d.root w with
    | none =>
      simp [he] at hi
      have hi' : i=d.next := by omega
      refine ⟨w,(⟨d.next,0,0,0⟩ : Entry).bump b,?_,?_⟩
      · rw [add_lookup,he]
        rfl
      · simpa using hi'.symm
    | some e =>
      simp [he] at hi
      omega

theorem dense_fold (xs : List (Block × List (Fin 4))) (d : Dictionary)
    (hd : Dense d) : Dense (foldBuild xs d) := by
  induction xs generalizing d with
  | nil => exact hd
  | cons e xs ih => exact ih _ (dense_add d e.1 e.2 hd)

theorem dense_build (xs : List (Block × List (Fin 4))) :
    Dense (build xs) :=
  dense_fold xs _ dense_empty

/-- Each allocated ID has a unique inserted word. -/
theorem dense_build_unique (xs : List (Block × List (Fin 4))) (i : ℕ)
    (hi : i<(build xs).next) :
    ∃! w,∃ e,lookup (build xs).root w=some e ∧ e.id=i := by
  obtain ⟨w,e,he,hid⟩ := dense_build xs i hi
  refine ⟨w,⟨e,he,hid⟩,?_⟩
  intro v hv
  obtain ⟨f,hf,hfid⟩ := hv
  exact (build_valid xs).2 _ _ _ _ hf he (hfid.trans hid.symm)

#print axioms dense_build
#print axioms dense_build_unique
end AssemblyP1.CleanTrieDenseIds
