import AssemblyP1.LengthOrderedRule
import AssemblyP1.LikelihoodRatioMarkov
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# Finite LO-P soundness: Markov + union bound + shortest-unbeaten rule (#506)

This module is the small Lean integration step requested by HANDOVER priority 7
(`docs/research/joint-input-linear-goal-506.md`, milestone 2 scope lock).

It composes two merged/proved ingredients:

* `AssemblyP1.LikelihoodRatioMarkov.lr_markov_pi`: for `n` iid reads from the
  truth's read law `p`, a single rival law `q` has product-likelihood ratio at
  least `Q` on a `p`-mass set of size at most `1 / Q` (Lemma 2(a) soundness,
  finite read space).
* `AssemblyP1.LengthOrderedRule.shortest_unbeaten_eq_truth`: the pure
  combinatorial Lemma 1 — if the truth is unbeaten and beats every
  shorter-or-equal non-equivalent candidate, then the shortest unbeaten
  candidate is equivalent to the truth.

The new theorem `lop_finite_soundness` combines a finite union bound over rival
candidates with Lemma 1. For each read vector outside the Markov-union bad set,
no longer-or-equal rival strongly beats the truth; therefore, assuming the
completeness property on that read vector (the Chernoff/LC side, supplied as a
hypothesis), the shortest unbeaten candidate is equivalent to the truth. The
bad set has total `p`-mass at most `|rivals| / Q`.

This is only the finite soundness/combinatorial skeleton of Theorem LO-P
(`docs/research/length-ordered-tournament-506.md`): it does not formalize the
completeness proof, the two-half algorithm, the branch list, `N*`, or the noisy
read model.
-/

open scoped BigOperators

namespace AssemblyP1.LOPFiniteSoundness

variable {Ω : Type*} [Fintype Ω]

/-- Per-rival bad set: read vectors where rival `j` reaches likelihood ratio at
least `Q` against the truth law `p`. -/
noncomputable def badSet (p : Ω → ℝ) (qj : Ω → ℝ) (n : ℕ) (Q : ℝ) :
    Finset (Fin n → Ω) :=
  (Finset.univ : Finset (Fin n → Ω)).filter
    (fun y => Q * (∏ i : Fin n, p (y i)) ≤ ∏ i : Fin n, qj (y i))

/-- Union bad set over a finite family of rivals. -/
noncomputable def badUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (q : ι → Ω → ℝ) (n : ℕ) (Q : ℝ) :
    Finset (Fin n → Ω) :=
  (Finset.univ : Finset ι).biUnion (fun j => badSet p (q j) n Q)

/-- Finite union bound for nonnegative weights. -/
private lemma sum_biUnion_le {ι β : Type*} [DecidableEq β] [Fintype ι]
    (t : ι → Finset β) (w : β → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ (Finset.univ : Finset ι).biUnion t, w x) ≤ ∑ j : ι, ∑ x ∈ t j, w x := by
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, w x :=
      Finset.sum_nonneg (fun x _ => hw x)
    have hunion :
        (∑ x ∈ t a ∪ s.biUnion t, w x) ≤
          (∑ x ∈ t a, w x) + (∑ x ∈ s.biUnion t, w x) := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := w)
      calc
        (∑ x ∈ t a ∪ s.biUnion t, w x)
            ≤ (∑ x ∈ t a ∪ s.biUnion t, w x) + ∑ x ∈ t a ∩ s.biUnion t, w x :=
                le_add_of_nonneg_right hnn
        _ = (∑ x ∈ t a, w x) + (∑ x ∈ s.biUnion t, w x) := h
    calc
      (∑ x ∈ t a ∪ s.biUnion t, w x)
          ≤ (∑ x ∈ t a, w x) + (∑ x ∈ s.biUnion t, w x) := hunion
      _ ≤ (∑ x ∈ t a, w x) + ∑ j ∈ s, ∑ x ∈ t j, w x := by
          exact add_le_add_left ih _

/-- Markov + union bound over finite rivals: the p-mass of read vectors on
which some rival reaches likelihood ratio at least `Q` is at most
`|rivals| / Q`. This is the finite soundness event bound used in Theorem LO-P. -/
theorem markov_union_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (q : ι → Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ j ω, 0 ≤ q j ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∀ j, ∑ ω, q j ω = 1)
    (n : ℕ) (Q : ℝ) (hQ : 0 < Q) :
    ∑ y ∈ badUnion p q n Q, ∏ i : Fin n, p (y i) ≤ (Fintype.card ι : ℝ) / Q := by
  classical
  let P : (Fin n → Ω) → ℝ := fun y => ∏ i : Fin n, p (y i)
  have hP : ∀ y, 0 ≤ P y := fun y => Finset.prod_nonneg (fun i _ => hp (y i))
  have hbi :
      (∑ y ∈ badUnion p q n Q, P y) ≤ ∑ j : ι, ∑ y ∈ badSet p (q j) n Q, P y := by
    simpa [badUnion, P] using (sum_biUnion_le (t := fun j => badSet p (q j) n Q) (w := P) hP)
  have hper : ∀ j : ι, ∑ y ∈ badSet p (q j) n Q, P y ≤ 1 / Q := by
    intro j
    simpa [badSet, P] using
      (LikelihoodRatioMarkov.lr_markov_pi (Ω := Ω) (p := p) (q := q j)
        hp (hq j) hp1 (hq1 j) n Q hQ)
  calc
    (∑ y ∈ badUnion p q n Q, P y)
        ≤ ∑ j : ι, ∑ y ∈ badSet p (q j) n Q, P y := hbi
    _ ≤ ∑ j : ι, (1 / Q) := by
          refine Finset.sum_le_sum ?_
          intro j _
          exact hper j
    _ = (Fintype.card ι : ℝ) / Q := by simp [Finset.sum_const, Finset.card_univ]

/-- LO-P finite read-space theorem statement (Markov+union soundness combined
with the shortest-unbeaten combinatorial rule).

Assumptions:
* `F` is a finite candidate set containing the truth `S`.
* `beats y g' g` is the contest relation on read vector `y` (only meaningful on
  longer-or-equal challengers, as in `LengthOrderedRule`).
* `sound` says: outside the bad union, no longer-or-equal rival in `F` beats `S`.
* `complete` says: outside the bad union, `S` beats every shorter-or-equal
  non-equivalent rival in `F`.

Conclusion: the bad union has `p`-mass at most `|ι| / Q` (Markov+union), and on
every read vector outside it the shortest-unbeaten rule returns a candidate
equivalent to `S` (Lemma 1). The completeness hypothesis is the finite-read
form of the Chernoff/LC side and is *not* proved here. -/
theorem lop_finite_soundness
    {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (q : ι → Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ j ω, 0 ≤ q j ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∀ j, ∑ ω, q j ω = 1)
    (n : ℕ) (Q : ℝ) (hQ : 0 < Q)
    (F : Finset α) (len : α → Nat) (equiv : α → α → Prop)
    (beats : (Fin n → Ω) → α → α → Prop) (S : α) (hS : S ∈ F)
    (sound : ∀ y, y ∉ badUnion p q n Q →
      ∀ g' ∈ F, len S ≤ len g' → ¬ beats y g' S)
    (complete : ∀ y, y ∉ badUnion p q n Q →
      ∀ g ∈ F, len g ≤ len S → ¬ equiv g S → beats y S g) :
    (∑ y ∈ badUnion p q n Q, ∏ i : Fin n, p (y i) ≤ (Fintype.card ι : ℝ) / Q) ∧
    (∀ y, y ∉ badUnion p q n Q →
      LengthOrderedRule.unbeaten F len (beats y) S ∧
        ∀ g, LengthOrderedRule.unbeaten F len (beats y) g → len g ≤ len S → equiv g S) := by
  refine ⟨markov_union_bound p q hp hq hp1 hq1 n Q hQ, ?_⟩
  intro y hy
  exact LengthOrderedRule.shortest_unbeaten_eq_truth F len (beats y) equiv S hS
    (sound y hy) (complete y hy)

#print axioms AssemblyP1.LOPFiniteSoundness.markov_union_bound
#print axioms AssemblyP1.LOPFiniteSoundness.lop_finite_soundness

end AssemblyP1.LOPFiniteSoundness
