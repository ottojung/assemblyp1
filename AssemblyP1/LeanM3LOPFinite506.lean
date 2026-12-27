import AssemblyP1.LengthOrderedErrorBound
import AssemblyP1.LikelihoodRatioMarkov
import Mathlib.Basic.Real.Basic

/-!
# LO-P finite second-half theorem: Markov + union bound over finite read spaces (#506, M3)

This module states one small exact combination of the two kernel-checked shells

- `AssemblyP1.LikelihoodRatioMarkov.lr_markov_pi_subpmf` (Markov soundness, sub-pmf
  rival laws), and
- `AssemblyP1.LengthOrderedErrorBound.error_le_sum` (finite union bound),

into the second-half error bound of Theorem LO-P over a finite read space
(`docs/research/lo-p-markov-union-506.md`, §4). It does not instantiate the
noisy read model, does not claim milestone 2/3 completion, and introduces no
`axiom`/`sorry`/`admit`.
-/

namespace AssemblyP1.LeanM3LOPFinite506

open AssemblyP1.LengthOrderedErrorBound

variable {α Ω : Type*} [Fintype Ω] [DecidableRel equiv]

/-- LO-P second half (finite, abstract filter-mass form).

Given a finite candidate set `F`, truth `S`, nonnegative sample weights `p`,
and constants `Q, δ, k`, if every longer-or-equal rival has soundness mass at
most `1/Q` and every shorter-or-equal non-equivalent rival has completeness mass
at most `δ/(8*k)`, and the resulting budget is at most `δ/4`, then the bad
sample mass is at most `δ/4`. The per-rival Markov bound
(`lr_markov_pi_subpmf`) is the intended discharge of the soundness hypothesis. -/
theorem lop_second_half_finite
    (F : Finset α) (len : α → Nat) (beats : Ω → α → α → Prop)
    [∀ ω g g', Decidable (beats ω g g')] (equiv : α → α → Prop) (S : α)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (Q δ : ℝ) (k : ℕ) (hk : 0 < k)
    (hsound : ∀ g' ∈ F.filter (fun g' => len S ≤ len g'),
        ∑ ω ∈ Finset.univ.filter (fun ω => beats ω g' S), p ω ≤ 1 / Q)
    (hcomplete : ∀ g ∈ F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S),
        ∑ ω ∈ Finset.univ.filter (fun ω => ¬ beats ω S g), p ω ≤ δ / (8 * k))
    (hbudget : ((F.filter (fun g' => len S ≤ len g')).card : ℝ) / Q
        + ((F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S)).card : ℝ) * δ / (8 * k)
        ≤ δ / 4) :
    ∑ ω ∈ Finset.univ.filter
        (fun ω => badSound F len beats S ω ∨ badComplete F len beats equiv S ω), p ω
      ≤ δ / 4 := by
  have her := error_le_sum F len beats equiv S p hp
  -- bound the sound side by (card_sound)/Q
  have hsound_side :
      (∑ g' ∈ F.filter (fun g' => len S ≤ len g'),
          ∑ ω ∈ Finset.univ.filter (fun ω => beats ω g' S), p ω)
        ≤ ((F.filter (fun g' => len S ≤ len g')).card : ℝ) / Q := by
    classical
    let sf := F.filter (fun g' => len S ≤ len g')
    have hpt : ∀ g' ∈ sf, (∑ ω ∈ Finset.univ.filter (fun ω => beats ω g' S), p ω) ≤ 1 / Q :=
      fun g' hg' => hsound g' hg'
    -- sum of per-rival bounds
    calc
      ∑ g' ∈ sf, ∑ ω ∈ Finset.univ.filter (fun ω => beats ω g' S), p ω
          ≤ ∑ g' ∈ sf, (1 / Q) := Finset.sum_le_sum (fun g' hg' => hpt g' hg')
      _ = (sf.card : ℝ) * (1 / Q) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (sf.card : ℝ) / Q := by rw [mul_one_div]
  -- bound the complete side by (card_complete)*δ/(8*k)
  have hcomplete_side :
      (∑ g ∈ F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S),
          ∑ ω ∈ Finset.univ.filter (fun ω => ¬ beats ω S g), p ω)
        ≤ ((F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S)).card : ℝ) * δ / (8 * k) := by
    classical
    let cf := F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S)
    have hpt : ∀ g ∈ cf, (∑ ω ∈ Finset.univ.filter (fun ω => ¬ beats ω S g), p ω) ≤ δ / (8 * k) :=
      fun g hg => hcomplete g hg
    calc
      ∑ g ∈ cf, ∑ ω ∈ Finset.univ.filter (fun ω => ¬ beats ω S g), p ω
          ≤ ∑ g ∈ cf, (δ / (8 * k)) := Finset.sum_le_sum (fun g hg => hpt g hg)
      _ = (cf.card : ℝ) * (δ / (8 * k)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (cf.card : ℝ) * δ / (8 * k) := by rw [mul_div_assoc]
  -- combine
  have htotal :
      (∑ g' ∈ F.filter (fun g' => len S ≤ len g'),
          ∑ ω ∈ Finset.univ.filter (fun ω => beats ω g' S), p ω)
      +
      (∑ g ∈ F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S),
          ∑ ω ∈ Finset.univ.filter (fun ω => ¬ beats ω S g), p ω)
        ≤ ((F.filter (fun g' => len S ≤ len g')).card : ℝ) / Q
          + ((F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S)).card : ℝ) * δ / (8 * k) := by
    exact add_le_add hsound_side hcomplete_side
  exact le_trans (le_trans her htotal) hbudget

end AssemblyP1.LeanM3LOPFinite506

#print axioms AssemblyP1.LeanM3LOPFinite506.lop_second_half_finite