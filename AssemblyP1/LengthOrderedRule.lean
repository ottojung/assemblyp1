import Mathlib.Data.Finset.Basic

/-!
Combinatorial core of the length-ordered tournament rule (#506).

This is pure combinatorics (no probability): given a finite candidate set,
lengths, a beat relation used only on longer-or-equal challengers, and an
abstract equivalence relation, the shortest unbeaten candidate is the truth.
It matches Lemma 1 of `docs/research/length-ordered-tournament-506.md`.
-/

namespace AssemblyP1.LengthOrderedRule

variable {α : Type*} (F : Finset α) (len : α → Nat) (beats : α → α → Prop)
  (equiv : α → α → Prop)

/-- A candidate is unbeaten when it lies in `F` and no longer-or-equal candidate
beats it. -/
def unbeaten (g : α) : Prop :=
  g ∈ F ∧ ∀ g' ∈ F, len g ≤ len g' → ¬ beats g' g

/-- The truth is unbeaten, and every unbeaten candidate no longer than the truth
is equivalent to the truth. -/
theorem shortest_unbeaten_eq_truth (S : α) (hS : S ∈ F)
    (hsound : ∀ g' ∈ F, len S ≤ len g' → ¬ beats g' S)
    (hcomplete : ∀ g ∈ F, len g ≤ len S → ¬ equiv g S → beats S g) :
    unbeaten F len beats S ∧
      ∀ g, unbeaten F len beats g → len g ≤ len S → equiv g S := by
  refine ⟨⟨hS, hsound⟩, ?_⟩
  intro g hg hgle
  by_contra hne
  exact hg.2 S hS hgle (hcomplete g hg.1 hgle hne)

/-- Any unbeaten candidate that minimizes length over unbeaten candidates is
equivalent to the truth. -/
theorem equiv_of_unbeaten_minimal (S g : α) (hS : S ∈ F)
    (hsound : ∀ g' ∈ F, len S ≤ len g' → ¬ beats g' S)
    (hcomplete : ∀ g ∈ F, len g ≤ len S → ¬ equiv g S → beats S g)
    (hg : unbeaten F len beats g)
    (hmin : ∀ g', unbeaten F len beats g' → len g ≤ len g') :
    equiv g S := by
  have hmain := shortest_unbeaten_eq_truth F len beats equiv S hS hsound hcomplete
  exact hmain.2 g hg (hmin S hmain.1)

end AssemblyP1.LengthOrderedRule

#print axioms AssemblyP1.LengthOrderedRule.shortest_unbeaten_eq_truth
#print axioms AssemblyP1.LengthOrderedRule.equiv_of_unbeaten_minimal
