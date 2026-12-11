import AssemblyP1.Noisy5AdjacentLower
import AssemblyP1.CleanUnrestrictedComparator

/-! Unrestricted noisy comparators at exactly 5% noise (milestone 3 of #506,
algorithm-independent part).

`Noisy5AdjacentLower.Feasible5` is the finite-output analogue of milestone 1's
`CleanMinimaxDefinition.Feasible`, so the adjacent lower bound as formalized
covers finitely supported randomized kernels verbatim. This file proves the
noisy analogue of `CleanUnrestrictedComparator.feasible_iff`: an arbitrary
countably supported comparator for the 5% law can move all mass outside the
bounded truth class to one default genome without decreasing its success on
any truth in `InClass B L`, hence `Feasible5U ↔ Feasible5`. It also provides
the noisy `deterministic_feasible` wrapper and restates the adjacent lower
bound for the unrestricted notion.

No 5% algorithm or upper bound is claimed here (milestone 2 of #506 is open),
and no feasible sample size is proved to exist. -/
namespace AssemblyP1.Noisy5UnrestrictedComparator

open Finset SourceFaithfulIs ResearchQuestions
open FiniteReadRecovery FiniteReadRecoveryGenome CleanBoundaryL CleanMinimaxDefinition
open NoisyReadModel Noisy5AdjacentLower CleanUnrestrictedComparator
open scoped Classical BigOperators

/-- Arbitrary countably supported output laws for the 5% noisy read model,
not restricted to a finite output set: the noisy analogue of
`CleanUnrestrictedComparator.Feasible`. The comparator may depend on `B` and
has no time bound. -/
def Feasible5U (B L n : ℕ) (δ : ℝ) : Prop :=
  ∃ A : (Fin n → DNARead L) → DNAGenome → ℝ,
    (∀ r, (∀ D, 0 ≤ A r D) ∧ Summable (A r) ∧ ∑' D, A r D = 1) ∧
    ∀ S, InClass B L S →
      ∑ r, tupleLikelihood (noisy5Law S L) n r * fullError A r S ≤ δ

/-- A countably supported 5%-noise comparator can be replaced by a finitely
supported one without increasing its error on any truth in `InClass B L`:
all mass outside the finite bounded genome set is moved to one default word. -/
theorem finite_of_unrestricted5 (B L n : ℕ) (δ : ℝ)
    (h : Feasible5U B L n δ) : Feasible5 B L n δ := by
  obtain ⟨A, hA, herr⟩ := h
  let d := CleanStatisticalTheorem.fallback 1
  let C := insert d (boundedGenomes B)
  let extra := fun r => 1 - ∑ D ∈ C, A r D
  let A' := fun r D => A r D + (if D = d then extra r else 0)
  have hd : d ∈ C := Finset.mem_insert_self _ _
  have hextra (r : Fin n → DNARead L) : 0 ≤ extra r := by
    have hl := (hA r).2.1.sum_le_tsum C (fun D _ => (hA r).1 D)
    rw [(hA r).2.2] at hl
    unfold extra
    linarith
  have hA' (r : Fin n → DNARead L) :
      (∀ D, 0 ≤ A' r D) ∧ ∑ D ∈ C, A' r D = 1 := by
    constructor
    · intro D
      unfold A'
      apply add_nonneg ((hA r).1 D)
      split_ifs
      · exact hextra r
      · exact le_rfl
    · unfold A'
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hd]
      unfold extra
      ring
  refine ⟨C, A', hA', ?_⟩
  intro S hS
  apply le_trans _ (herr S hS)
  apply Finset.sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left
  · rw [errorMass_eq_one_sub A' C hA', full_error_eq A r S C
      (hA r).1 (hA r).2.1 (hA r).2.2]
    · apply sub_le_sub_left
      unfold outputMass
      apply Finset.sum_le_sum
      intro D _
      apply mul_le_mul_of_nonneg_right
      · unfold A'
        have hx : 0 ≤ (if D = d then extra r else 0) := by
          split_ifs <;> simp [hextra]
        linarith
      · split_ifs <;> norm_num
    · intro D hr
      apply Finset.mem_insert_of_mem
      apply (mem_bounded B D).mpr
      exact hr.choose.trans_le hS.2.2.1
  · exact tupleLikelihood_nonneg _ _ _ (noisy5Law_isPmf S L).1

/-- Every finitely supported 5%-noise comparator is a countably supported
one, by extending it with zero mass outside its finite output set. -/
theorem unrestricted_of_finite5 (B L n : ℕ) (δ : ℝ)
    (h : Feasible5 B L n δ) : Feasible5U B L n δ := by
  obtain ⟨C, A, hA, herr⟩ := h
  let A' := fun r D => if D ∈ C then A r D else 0
  have hs (r : Fin n → DNARead L) : ∀ D ∉ C, A' r D = 0 := by
    intro D hD
    simp [A', hD]
  refine ⟨A', ?_, ?_⟩
  · intro r
    refine ⟨?_, summable_of_ne_finset_zero (hs r), ?_⟩
    · intro D
      unfold A'
      split_ifs
      · exact (hA r).1 D
      · exact le_rfl
    · rw [tsum_eq_sum (hs r)]
      calc
        ∑ D ∈ C, A' r D = ∑ D ∈ C, A r D := by
          apply Finset.sum_congr rfl
          intro D hD
          simp [A', hD]
        _ = 1 := (hA r).2
  · intro S hS
    have he (r : Fin n → DNARead L) : fullError A' r S = errorMass A C r S := by
      unfold fullError errorMass
      rw [tsum_eq_sum (s := C) (by intro D hD; simp [A', hD])]
      apply Finset.sum_congr rfl
      intro D hD
      simp [A', hD]
    simp_rw [he]
    exact herr S hS

/-- The noisy analogue of `CleanUnrestrictedComparator.feasible_iff`: the
finite-output and countably supported 5%-noise comparators are equivalent. -/
theorem feasible5U_iff (B L n : ℕ) (δ : ℝ) :
    Feasible5U B L n δ ↔ Feasible5 B L n δ :=
  ⟨finite_of_unrestricted5 B L n δ, unrestricted_of_finite5 B L n δ⟩

/-- Noisy analogue of `CleanMinimaxDefinition.deterministic_feasible`: a
deterministic estimator whose rotation-failure probability is at most `δ` on
every truth in `InClass B L` is a feasible 5%-noise comparator. -/
theorem deterministic_feasible5 (B L n : ℕ) (δ : ℝ)
    (A : (Fin n → DNARead L) → DNAGenome)
    (hA : ∀ S, InClass B L S →
      eventProb (noisy5Law S L) n (fun r => ¬ IsRotation (A r) S) ≤ δ) :
    Feasible5 B L n δ := by
  classical
  let C := Finset.univ.image A
  let K := fun r D => if D = A r then (1 : ℝ) else 0
  have hmem (r : Fin n → DNARead L) : A r ∈ C :=
    Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
  refine ⟨C, K, ?_, ?_⟩
  · intro r
    refine ⟨fun D => by dsimp [K]; split_ifs <;> norm_num, ?_⟩
    dsimp [K]
    rw [Finset.sum_ite_eq', ite_eq_left (hmem r)]
  · intro S hS
    have he (r : Fin n → DNARead L) :
        errorMass K C r S = (if IsRotation (A r) S then 0 else 1) := by
      unfold errorMass
      rw [Finset.sum_eq_single (A r)]
      · simp [K]
      · intro D _ hD
        simp [K, hD]
      · exact fun h => False.elim (h (hmem r))
    simp_rw [he]
    have hh := hA S hS
    refine le_trans ?_ hh
    unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : IsRotation (A r) S <;> simp [hr]

/-- The adjacent lower bound restated for the unrestricted notion: every
countably supported 5%-noise comparator at `B > L` pays
`B⁴ log(1/δ) / (684 · v5 · L)`. -/
theorem feasible5U_lower (B L n : ℕ) (hL : 2 ≤ L) (hBL : L < B)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (h : Feasible5U B L n δ) :
    ((B : ℝ)) ^ 4 * Real.log (1 / δ) / (684 * v5 * (L : ℝ)) ≤ (n : ℝ) :=
  feasible5_lower B L n hL hBL δ hδ0 hδ ((feasible5U_iff B L n δ).mp h)

#print axioms finite_of_unrestricted5
#print axioms unrestricted_of_finite5
#print axioms feasible5U_iff
#print axioms deterministic_feasible5
#print axioms feasible5U_lower

end AssemblyP1.Noisy5UnrestrictedComparator
