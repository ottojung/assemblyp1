import AssemblyP1.Noisy5TwoDefectLower
import AssemblyP1.Noisy5UnrestrictedComparator

/-! Uniform read-count lower bound at exactly 5% noise (milestone 3 of
#506, lower-bound side).

This file assembles the two kernel-checked lower bounds already on `main`
into one statement uniform in `B ≥ L` and `0 < δ ≤ 1/8`:

* `B > L`: the adjacent one-`C` bound of `Noisy5AdjacentLower.feasible5U_lower`,
  `B⁴ log(1/δ) / (684 v5 L) ≤ n` with `v5 = 45472/855`;
* `B = L`: the combined one-defect/two-defect Fano bound of
  `Noisy5TwoDefectLower.feasible5U_full_length_combined`,
  `10⁻⁸ L (log₂(1/δ) + ln L) ≤ n`.

The explicit closed form `NstarLB B L δ` is the maximum of the two audited
lower bounds (the `B⁴` term is present only for `B > L`, because the
adjacent argument makes no claim at `B = L`). The main theorem proves
`NstarLB B L δ ≤ n` for every finitely supported randomized comparator
`Feasible5` (equivalently every countably supported `Feasible5U`) that is
correct with probability at least `1 - δ` on every truth of the benchmark
class `InClass B L`. The comparator may know `B` (as `N*` allows), so this
is a fortiori a bound for a length-blind estimator that is given neither
`h` nor `B`.

The constant `c_B = 1/52500` used by the composition notes is not the exact
constant of the adjacent argument, which is `ln 2 / (684 v5)`. This file
proves `1/52500 ≤ ln 2 / (684 v5)` from Mathlib's `0.6931471803 < ln 2`;
the exact constant is slightly larger (about `1/52480`).

No 5% algorithm, upper bound or runtime bound is claimed. `NstarLB` is a
proved lower bound for `N*`, not an exact evaluation of `N*`; the matching
upper bounds are milestone 2 and are not formalized here. The `Nstar5`
packaging is conditional on feasibility somewhere, since existence of a
feasible comparator is exactly the open upper-bound direction. -/

namespace AssemblyP1.Noisy5LowerBoundAssembly

open AssemblyP1
open Finset FiniteReadRecovery
open SourceFaithfulIs ResearchQuestions
open NoisyReadModel Noisy5AdjacentLower Noisy5UnrestrictedComparator
open Noisy5FullLengthLower Noisy5TwoDefectLower CleanBoundaryL
open scoped BigOperators Classical

/-- The benchmark class is monotone in the length ceiling `B`. -/
theorem inClass_mono {B B' L : ℕ} (hBB : B' ≤ B) {S : DNAGenome}
    (hS : InClass B' L S) : InClass B L S :=
  ⟨hS.1, hS.2.1, hS.2.2.1.trans hBB, hS.2.2.2⟩

/-- A comparator feasible at ceiling `B` is feasible at every smaller
ceiling: this is `X5(1)`, monotonicity of `N*` in `B`. -/
theorem feasible5U_mono {B B' L n : ℕ} {δ : ℝ} (hBB : B' ≤ B)
    (h : Feasible5U B L n δ) : Feasible5U B' L n δ := by
  obtain ⟨A, hA, herr⟩ := h
  exact ⟨A, hA, fun S hS => herr S (inClass_mono hBB hS)⟩

/-- The same monotonicity for the finitely supported comparator. -/
theorem feasible5_mono {B B' L n : ℕ} {δ : ℝ} (hBB : B' ≤ B)
    (h : Feasible5 B L n δ) : Feasible5 B' L n δ :=
  (feasible5U_iff B' L n δ).mp (feasible5U_mono hBB ((feasible5U_iff B L n δ).mpr h))

/-- The explicit lower-bound closed form for `N*(B,L,δ)`:

`max { B⁴ t / (52500 L)  (if B > L),  10⁻⁸ L (t + ln L) }`, `t = log₂(1/δ)`.

It is a proved lower bound, not an exact formula for `N*`. -/
noncomputable def NstarLB (B L : ℕ) (δ : ℝ) : ℝ :=
  max (if L < B then (1 / 52500 : ℝ) * (B : ℝ) ^ 4 *
        (Real.log (1 / δ) / Real.log 2) / (L : ℝ) else 0)
    ((1 / 100000000 : ℝ) * (L : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)))

/-- `1/52500 ≤ ln 2 / (684 v5)`: the sample constant of the composition
notes is below the exact adjacent-bound constant. -/
theorem sample_constant_le : (1 / 52500 : ℝ) ≤ Real.log 2 / (684 * v5) := by
  have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hv5 : v5 = 45472 / 855 := rfl
  have hleft : (684 : ℝ) * (45472 / 855) = 181888 / 5 := by norm_num
  have hpos : (0 : ℝ) < 684 * v5 := mul_pos (by norm_num) v5_pos
  rw [le_div_iff₀ hpos, hv5, hleft]
  nlinarith

/-- Every feasible comparator at `B ≥ L` pays the explicit closed form. -/
theorem feasible5U_NstarLB_le (B L n : ℕ) (hL : 2 ≤ L) (hBL : L ≤ B)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (h : Feasible5U B L n δ) :
    NstarLB B L δ ≤ (n : ℝ) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hv5pos : 0 < v5 := v5_pos
  have hδlog : 0 ≤ Real.log (1 / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hconst : (684 : ℝ) * v5 ≤ 52500 * Real.log 2 := by
    have h := sample_constant_le
    have hpos : (0 : ℝ) < 684 * v5 := mul_pos (by norm_num) hv5pos
    rw [le_div_iff₀ hpos] at h
    linarith
  have hLL : Feasible5U L L n δ := feasible5U_mono hBL h
  have hLterm : (1 / 100000000 : ℝ) * (L : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤ (n : ℝ) :=
    feasible5U_full_length_combined L n hL δ hδ0 hδ hLL
  have hBterm : (if L < B then (1 / 52500 : ℝ) * (B : ℝ) ^ 4 *
        (Real.log (1 / δ) / Real.log 2) / (L : ℝ) else 0) ≤ (n : ℝ) := by
    by_cases hBL' : L < B
    · simp only [hBL', ite_true]
      have hbase := feasible5U_lower B L n hL hBL' δ hδ0 hδ h
      have hB4 : 0 ≤ (B : ℝ) ^ 4 := by positivity
      have hden : (0 : ℝ) < 684 * v5 * (L : ℝ) :=
        mul_pos (mul_pos (by norm_num) hv5pos) hLpos
      have hbase_nonneg : 0 ≤ (B : ℝ) ^ 4 * Real.log (1 / δ) /
          (684 * v5 * (L : ℝ)) :=
        div_nonneg (mul_nonneg hB4 hδlog) hden.le
      have hfac : (684 * v5) / (52500 * Real.log 2) ≤ 1 := by
        rw [div_le_one (mul_pos (by norm_num) hlog2)]
        exact hconst
      have hEq : (1 / 52500 : ℝ) * (B : ℝ) ^ 4 *
            (Real.log (1 / δ) / Real.log 2) / (L : ℝ) =
          ((B : ℝ) ^ 4 * Real.log (1 / δ) / (684 * v5 * (L : ℝ))) *
            ((684 * v5) / (52500 * Real.log 2)) := by
        have hlog2ne : Real.log 2 ≠ 0 := hlog2.ne'
        have hv5ne : v5 ≠ 0 := hv5pos.ne'
        have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
        field_simp
      rw [hEq]
      calc ((B : ℝ) ^ 4 * Real.log (1 / δ) / (684 * v5 * (L : ℝ))) *
            ((684 * v5) / (52500 * Real.log 2))
          ≤ ((B : ℝ) ^ 4 * Real.log (1 / δ) / (684 * v5 * (L : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left hfac hbase_nonneg
        _ = (B : ℝ) ^ 4 * Real.log (1 / δ) / (684 * v5 * (L : ℝ)) := by ring
        _ ≤ (n : ℝ) := hbase
    · simp only [hBL', ite_false]
      positivity
  unfold NstarLB
  exact max_le hBterm hLterm

/-- The closed form for finitely supported comparators. -/
theorem feasible5_NstarLB_le (B L n : ℕ) (hL : 2 ≤ L) (hBL : L ≤ B)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (h : Feasible5 B L n δ) :
    NstarLB B L δ ≤ (n : ℝ) :=
  feasible5U_NstarLB_le B L n hL hBL δ hδ0 hδ
    ((feasible5U_iff B L n δ).mpr h)

/-- The threshold form: conditional on feasibility somewhere,
`NstarLB ≤ Nstar5`. -/
theorem Nstar5_NstarLB_le (B L : ℕ) (hL : 2 ≤ L) (hBL : L ≤ B)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (h : ∃ n, Feasible5 B L n δ) :
    NstarLB B L δ ≤ ((Nstar5 B L δ h : ℕ) : ℝ) :=
  feasible5_NstarLB_le B L _ hL hBL δ hδ0 hδ (Nstar5_feasible B L δ h)

/-- A deterministic estimator correct with probability at least `1 - δ` on
every benchmark truth at ceiling `B` pays the closed form. -/
theorem deterministic_NstarLB_le (B L n : ℕ) (hL : 2 ≤ L) (hBL : L ≤ B)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    (A : (Fin n → DNARead L) → DNAGenome)
    (hA : ∀ S, InClass B L S →
      eventProb (noisy5Law S L) n (fun r => ¬ IsRotation (A r) S) ≤ δ) :
    NstarLB B L δ ≤ (n : ℝ) :=
  feasible5_NstarLB_le B L n hL hBL δ hδ0 hδ
    (deterministic_feasible5 B L n δ A hA)

/-- The length-blind form: the estimator's type mentions no ceiling `B`, and
the correctness hypothesis quantifies over every `B' ≥ L`. It is given
neither `h` nor `B`. -/
theorem lengthBlind_NstarLB_le (B L n : ℕ) (hL : 2 ≤ L) (hBL : L ≤ B)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    (A : (Fin n → DNARead L) → DNAGenome)
    (hA : ∀ B' : ℕ, L ≤ B' → ∀ S, InClass B' L S →
      eventProb (noisy5Law S L) n (fun r => ¬ IsRotation (A r) S) ≤ δ) :
    NstarLB B L δ ≤ (n : ℝ) :=
  deterministic_NstarLB_le B L n hL hBL δ hδ0 hδ A
    (fun S hS => hA B hBL S hS)

#print axioms inClass_mono
#print axioms feasible5U_mono
#print axioms feasible5_mono
#print axioms sample_constant_le
#print axioms feasible5U_NstarLB_le
#print axioms feasible5_NstarLB_le
#print axioms Nstar5_NstarLB_le
#print axioms deterministic_NstarLB_le
#print axioms lengthBlind_NstarLB_le

end AssemblyP1.Noisy5LowerBoundAssembly
