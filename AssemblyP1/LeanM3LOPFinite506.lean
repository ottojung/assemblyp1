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
open Classical

variable {α Ω : Type*} [Fintype Ω]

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
    (Q δ : ℝ) (k : ℕ) (_hk : 0 < k)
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

/-- Product-likelihood ratio beat relation on `n` independent reads:
`g1` beats `g2` when `Q * ∏ qLaw(g2, y_i) ≤ ∏ qLaw(g1, y_i)`. -/
def prodBeats {Ωread : Type*} (qLaw : α → Ωread → ℝ) (Q : ℝ) (n : ℕ)
    (y : Fin n → Ωread) (g1 g2 : α) : Prop :=
  Q * (∏ i : Fin n, qLaw g2 (y i)) ≤ ∏ i : Fin n, qLaw g1 (y i)

/-- Soundness mass bound discharged by the sub-pmf product Markov lemma:
for a true pmf `qLaw S` and a rival sub-pmf `qLaw g'`, the product mass of
samples where `g'` beats `S` by ratio `Q` is at most `1/Q`. -/
theorem soundness_mass_of_subpmf {Ωread : Type*} [Fintype Ωread]
    (qLaw : α → Ωread → ℝ) (Q : ℝ) (hQ : 0 < Q) (n : ℕ)
    (hqLaw_nonneg : ∀ g ω, 0 ≤ qLaw g ω)
    (S : α) (hS_mass : ∑ ω, qLaw S ω = 1)
    (g' : α) (hg'_mass : ∑ ω, qLaw g' ω ≤ 1) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → Ωread => prodBeats qLaw Q n y g' S),
        (∏ i : Fin n, qLaw S (y i)) ≤ 1 / Q := by
  unfold prodBeats
  exact AssemblyP1.LikelihoodRatioMarkov.lr_markov_pi_subpmf (Ω := Ωread)
      (p := qLaw S) (q := qLaw g') (hp := hqLaw_nonneg S) (hq := hqLaw_nonneg g')
      hS_mass hg'_mass n Q hQ

/-- LO-P finite second half with soundness discharged by sub-pmf product Markov.
This combines `lop_second_half_finite` with `lr_markov_pi_subpmf`: only the
completeness (Chernoff) hypotheses and the budget remain. -/
theorem lop_second_half_finite_product_sound
    {Ωread : Type*} [Fintype Ωread]
    (F : Finset α) (len : α → Nat) (equiv : α → α → Prop) (S : α)
    (qLaw : α → Ωread → ℝ)
    (hqLaw_nonneg : ∀ g ω, 0 ≤ qLaw g ω)
    (hS_mass : ∑ ω, qLaw S ω = 1)
    (hqLaw_mass : ∀ g' ∈ F.filter (fun g' => len S ≤ len g'), ∑ ω, qLaw g' ω ≤ 1)
    (Q δ : ℝ) (hQ : 0 < Q) (k : ℕ) (hk : 0 < k) (n : ℕ)
    (hcomplete : ∀ g ∈ F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S),
        ∑ y ∈ Finset.univ.filter (fun y : Fin n → Ωread => ¬ prodBeats qLaw Q n y S g),
          (∏ i : Fin n, qLaw S (y i)) ≤ δ / (8 * k))
    (hbudget : ((F.filter (fun g' => len S ≤ len g')).card : ℝ) / Q
        + ((F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S)).card : ℝ) * δ / (8 * k)
        ≤ δ / 4) :
    ∑ y ∈ Finset.univ.filter
        (fun y : Fin n → Ωread =>
          badSound F len (prodBeats qLaw Q n) S y ∨
          badComplete F len (prodBeats qLaw Q n) equiv S y),
      (∏ i : Fin n, qLaw S (y i)) ≤ δ / 4 := by
  refine lop_second_half_finite F len (prodBeats qLaw Q n) equiv S
      (fun y => ∏ i : Fin n, qLaw S (y i)) ?_ Q δ k hk ?_ hcomplete hbudget
  · intro y
    exact Finset.prod_nonneg (fun i _ => hqLaw_nonneg S (y i))
  · intro g' hg'
    exact soundness_mass_of_subpmf qLaw Q hQ n hqLaw_nonneg S hS_mass g' (hqLaw_mass g' hg')

/-- Concrete noisy DNA read law at `ε = 1/20`: a pmf on single reads
`DNARead L` for every genome. This is the project read law
`AssemblyP1.NoisyReadModel.noisyLaw` specialised to the milestone-3 rate. -/
noncomputable abbrev noisyEpsilon506 : ℝ := (1 : ℝ) / 20

-- Nonnegativity of the concrete noisy read law (from `noisyLaw_isPmf`).
theorem noisyLaw_nonneg_506 (L : ℕ) (g : DNAGenome) (ω : DNARead L) :
    0 ≤ AssemblyP1.NoisyReadModel.noisyLaw noisyEpsilon506 g L ω := by
  exact (AssemblyP1.NoisyReadModel.noisyLaw_isPmf noisyEpsilon506
      (by norm_num) (by norm_num) g L).1 ω

-- The concrete noisy read law is a pmf: total mass one.
theorem noisyLaw_mass_one_506 (L : ℕ) (g : DNAGenome) :
    ∑ ω : DNARead L, AssemblyP1.NoisyReadModel.noisyLaw noisyEpsilon506 g L ω = 1 := by
  exact (AssemblyP1.NoisyReadModel.noisyLaw_isPmf noisyEpsilon506
      (by norm_num) (by norm_num) g L).2

-- Product-measure identification: the `n`-read product under the concrete
noisy law is definitionally the project `tupleLikelihood`.
theorem noisy_tupleLikelihood_eq_prod_506 (L : ℕ) (S : DNAGenome) (n : ℕ)
    (y : Fin n → DNARead L) :
    AssemblyP1.FiniteReadRecovery.tupleLikelihood
        (AssemblyP1.NoisyReadModel.noisyLaw noisyEpsilon506 S L) n y
      = ∏ i : Fin n, AssemblyP1.NoisyReadModel.noisyLaw noisyEpsilon506 S L (y i) := by
  rfl

-- Soundness sub-pmf hypothesis discharged for the concrete noisy read model:
for a true pmf law `noisyLaw S` and a rival law `noisyLaw g'`, the product
mass of samples where `g'` beats `S` by ratio `Q` is at most `1/Q`. This
instantiates `soundness_mass_of_subpmf` with `qLaw = noisyLaw (1/20)`.
theorem noisy_soundness_mass_506 (L : ℕ) (S g' : DNAGenome) (Q : ℝ) (hQ : 0 < Q)
    (n : ℕ) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → DNARead L =>
        prodBeats (fun g ω => AssemblyP1.NoisyReadModel.noisyLaw noisyEpsilon506 g L ω)
          Q n y g' S),
      (∏ i : Fin n, AssemblyP1.NoisyReadModel.noisyLaw noisyEpsilon506 S L (y i))
        ≤ 1 / Q := by
  exact soundness_mass_of_subpmf
      (fun g ω => AssemblyP1.NoisyReadModel.noisyLaw noisyEpsilon506 g L ω)
      hQ n
      (fun g ω => noisyLaw_nonneg_506 L g ω)
      S (noisyLaw_mass_one_506 L S)
      g' (le_of_eq (noisyLaw_mass_one_506 L g'))

-- Concrete LO-P second half with the noisy DNA read model and soundness
discharged by sub-pmf product Markov. Only the per-rival completeness
(Chernoff) hypotheses and the budget remain.
theorem lop_second_half_noisy_product_sound_506
    (L : ℕ)
    (F : Finset DNAGenome) (len : DNAGenome → ℕ) (equiv : DNAGenome → DNAGenome → Prop) (S : DNAGenome)
    (Q δ : ℝ) (hQ : 0 < Q) (k : ℕ) (hk : 0 < k) (n : ℕ)
    (hcomplete : ∀ g ∈ F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S),
        ∑ y ∈ Finset.univ.filter (fun y : Fin n → DNARead L =>
            ¬ prodBeats (fun g ω => AssemblyP1.NoisyReadModel.noisyLaw noisyEpsilon506 g L ω)
              Q n y S g),
        AssemblyP1.FiniteReadRecovery.tupleLikelihood
          (AssemblyP1.NoisyReadModel.noisyLaw noisyEpsilon506 S L) n y
          ≤ δ / (8 * k))
    (hbudget : ((F.filter (fun g' => len S ≤ len g')).card : ℝ) / Q
        + ((F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S)).card : ℝ) * δ / (8 * k)
        ≤ δ / 4) :
    ∑ y ∈ Finset.univ.filter
        (fun y : Fin n → DNARead L =>
          badSound F len
            (prodBeats (fun g ω => AssemblyP1.NoisyReadModel.noisyLaw noisyEpsilon506 g L ω) Q n)
            S y ∨
          badComplete F len
            (prodBeats (fun g ω => AssemblyP1.NoisyReadModel.noisyLaw noisyEpsilon506 g L ω) Q n)
            equiv S y),
      AssemblyP1.FiniteReadRecovery.tupleLikelihood
        (AssemblyP1.NoisyReadModel.noisyLaw noisyEpsilon506 S L) n y
        ≤ δ / 4 := by
  let qLaw := fun g ω => AssemblyP1.NoisyReadModel.noisyLaw noisyEpsilon506 g L ω
  have hqLaw_nonneg : ∀ g ω, 0 ≤ qLaw g ω := by
    intro g ω
    exact noisyLaw_nonneg_506 L g ω
  have hS_mass : ∑ ω, qLaw S ω = 1 := by
    exact noisyLaw_mass_one_506 L S
  have hqLaw_mass : ∀ g' ∈ F.filter (fun g' => len S ≤ len g'), ∑ ω, qLaw g' ω ≤ 1 := by
    intro g' _
    exact le_of_eq (noisyLaw_mass_one_506 L g')
  have hcomplete' : ∀ g ∈ F.filter (fun g => len g ≤ len S ∧ ¬ equiv g S),
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → DNARead L => ¬ prodBeats qLaw Q n y S g),
        (∏ i : Fin n, qLaw S (y i)) ≤ δ / (8 * k) := by
    intro g hg
    have := hcomplete g hg
    -- rewrite product mass as tupleLikelihood (definitionally equal)
    simpa [qLaw] using this
  refine lop_second_half_finite_product_sound F len equiv S qLaw
      hqLaw_nonneg hS_mass hqLaw_mass Q δ hQ k hk n hcomplete' hbudget
end AssemblyP1.LeanM3LOPFinite506

#print axioms AssemblyP1.LeanM3LOPFinite506.lop_second_half_finite
#print axioms AssemblyP1.LeanM3LOPFinite506.soundness_mass_of_subpmf
#print axioms AssemblyP1.LeanM3LOPFinite506.lop_second_half_finite_product_sound