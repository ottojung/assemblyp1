import AssemblyP1.LengthOrderedRule
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Basic.Real.Basic

/-!
Error bound for the length-ordered tournament rule (#506).

This packages the combinatorial core `LengthOrderedRule` with a union bound
over a weighted finite sample space. It matches Lemma 1 and the union-bound
shape of Theorem LO-P in `docs/research/length-ordered-tournament-506.md`.
-/

open scoped BigOperators
open Classical

namespace AssemblyP1.LengthOrderedErrorBound

variable {α Ω : Type*}

/-- A sample is sound-bad when some longer-or-equal candidate beats the truth. -/
def badSound (F : Finset α) (len : α → Nat) (beats : Ω → α → α → Prop) (S : α)
    (ω : Ω) : Prop :=
  ∃ g' ∈ F, len S ≤ len g' ∧ beats ω g' S

/-- A sample is complete-bad when some shorter-or-equal non-equivalent candidate
is not beaten by the truth. -/
def badComplete (F : Finset α) (len : α → Nat) (beats : Ω → α → α → Prop)
    (equiv : α → α → Prop) (S : α) (ω : Ω) : Prop :=
  ∃ g ∈ F, len g ≤ len S ∧ ¬ equiv g S ∧ ¬ beats ω S g

/-- On a good sample, any shortest unbeaten candidate is equivalent to the
truth. -/
theorem good_imp_truth (F : Finset α) (len : α → Nat)
    (beats : Ω → α → α → Prop) (equiv : α → α → Prop) (S : α) (hS : S ∈ F)
    (ω : Ω)
    (hgood : ¬ badSound F len beats S ω ∧ ¬ badComplete F len beats equiv S ω)
    (g : α) (hg : LengthOrderedRule.unbeaten F len (beats ω) g)
    (hmin : ∀ g', LengthOrderedRule.unbeaten F len (beats ω) g' → len g ≤ len g') :
    equiv g S := by
  refine
    LengthOrderedRule.equiv_of_unbeaten_minimal F len (beats ω) equiv S g hS ?_ ?_ hg hmin
  · intro g' hg' hle hbeats
    exact hgood.1 ⟨g', hg', hle, hbeats⟩
  · intro g hg hle hne
    by_contra hnotbeats
    exact hgood.2 ⟨g, hg, hle, hne, hnotbeats⟩

private lemma sum_union_le {β : Type*} [DecidableEq β] (s t : Finset β) (p : β → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) :
    (∑ ω ∈ s ∪ t, p ω) ≤ (∑ ω ∈ s, p ω) + (∑ ω ∈ t, p ω) := by
  have h : (∑ ω ∈ s ∪ t, p ω) + ∑ ω ∈ s ∩ t, p ω = (∑ ω ∈ s, p ω) + ∑ ω ∈ t, p ω :=
    Finset.sum_union_inter
  have hnn : 0 ≤ ∑ ω ∈ s ∩ t, p ω := by
    refine Finset.sum_nonneg ?_
    intro ω _
    exact hp ω
  calc
    (∑ ω ∈ s ∪ t, p ω)
        ≤ (∑ ω ∈ s ∪ t, p ω) + ∑ ω ∈ s ∩ t, p ω := le_add_of_nonneg_right hnn
    _ = (∑ ω ∈ s, p ω) + ∑ ω ∈ t, p ω := h

private lemma sum_biUnion_le {ι β : Type*} [DecidableEq β] (s : Finset ι)
    (t : ι → Finset β) (p : β → ℝ) (hp : ∀ ω, 0 ≤ p ω) :
    (∑ ω ∈ s.biUnion t, p ω) ≤ ∑ i ∈ s, ∑ ω ∈ t i, p ω := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := sum_union_le (t a) (s.biUnion t) p hp
    calc
      (∑ ω ∈ t a ∪ s.biUnion t, p ω)
          ≤ (∑ ω ∈ t a, p ω) + (∑ ω ∈ s.biUnion t, p ω) := hunion
      _ ≤ (∑ ω ∈ t a, p ω) + ∑ i ∈ s, ∑ ω ∈ t i, p ω := by
          gcongr

/-- The bad-sample mass is bounded by the sum of per-pair soundness and
completeness masses. -/
theorem error_le_sum [Fintype Ω] (F : Finset α) (len : α → Nat) (beats : Ω → α → α → Prop)
    [∀ ω g g', Decidable (beats ω g g')] (equiv : α → α → Prop) (S : α)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) :
    (∑ ω ∈ (Finset.univ : Finset Ω).filter
        (fun ω => badSound F len beats S ω ∨ badComplete F len beats equiv S ω), p ω)
      ≤
    (∑ g' ∈ F.filter (fun g' => len S ≤ len g'),
        ∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => beats ω g' S), p ω)
      +
    (∑ g ∈ F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S),
        ∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => ¬ beats ω S g), p ω) := by
  classical
  let bad := (Finset.univ : Finset Ω).filter
      (fun ω => badSound F len beats S ω ∨ badComplete F len beats equiv S ω)
  let soundSet := F.filter (fun g' => len S ≤ len g')
  let completeSet := F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S)
  let soundTerm := fun g' : α =>
      (Finset.univ : Finset Ω).filter (fun ω => beats ω g' S)
  let completeTerm := fun g : α =>
      (Finset.univ : Finset Ω).filter (fun ω => ¬ beats ω S g)
  have hsub : bad ⊆ soundSet.biUnion soundTerm ∪ completeSet.biUnion completeTerm := by
    intro ω hω
    rcases Finset.mem_filter.mp hω with ⟨_, hbad⟩
    rcases hbad with hsound | hcomplete
    · rcases hsound with ⟨g', hg', hle, hbeats⟩
      refine Finset.mem_union.mpr (Or.inl ?_)
      refine Finset.mem_biUnion.mpr ⟨g', ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨hg', hle⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbeats⟩
    · rcases hcomplete with ⟨g, hg, hle, hne, hnbeats⟩
      refine Finset.mem_union.mpr (Or.inr ?_)
      refine Finset.mem_biUnion.mpr ⟨g, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨hg, by exact ⟨hle, hne⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnbeats⟩
  have hsum_subset :
      (∑ ω ∈ bad, p ω)
        ≤
      ∑ ω ∈ soundSet.biUnion soundTerm ∪ completeSet.biUnion completeTerm, p ω := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro ω _ hnot
    exact hp ω
  have hsound :
      (∑ ω ∈ soundSet.biUnion soundTerm, p ω)
        ≤
      ∑ g' ∈ soundSet, ∑ ω ∈ soundTerm g', p ω := by
    simpa [soundSet, soundTerm] using
      (sum_biUnion_le (s := soundSet) (t := soundTerm) (p := p) hp)
  have hcomplete :
      (∑ ω ∈ completeSet.biUnion completeTerm, p ω)
        ≤
      ∑ g ∈ completeSet, ∑ ω ∈ completeTerm g, p ω := by
    simpa [completeSet, completeTerm] using
      (sum_biUnion_le (s := completeSet) (t := completeTerm) (p := p) hp)
  calc
    (∑ ω ∈ bad, p ω)
        ≤ ∑ ω ∈ soundSet.biUnion soundTerm ∪ completeSet.biUnion completeTerm, p ω := hsum_subset
    _ ≤ (∑ ω ∈ soundSet.biUnion soundTerm, p ω)
          + (∑ ω ∈ completeSet.biUnion completeTerm, p ω) :=
            sum_union_le _ _ p hp
    _ ≤ (∑ g' ∈ soundSet, ∑ ω ∈ soundTerm g', p ω)
          + (∑ g ∈ completeSet, ∑ ω ∈ completeTerm g, p ω) := by
            gcongr
    _ = (∑ g' ∈ F.filter (fun g' => len S ≤ len g'),
          ∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => beats ω g' S), p ω)
        +
        (∑ g ∈ F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S),
          ∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω => ¬ beats ω S g), p ω) := by
          simp [soundSet, completeSet, soundTerm, completeTerm]

end AssemblyP1.LengthOrderedErrorBound

#print axioms AssemblyP1.LengthOrderedErrorBound.good_imp_truth
#print axioms AssemblyP1.LengthOrderedErrorBound.error_le_sum
