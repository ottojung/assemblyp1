import AssemblyP1.Noisy5BLGuardLag

/-!
# The mean step and the one-position moments of the `(Q)` input (#506 milestone 3, exactly `epsilon = 1/20`)

`docs/research/lean-506-guard-q-506.md` reduces the `(Q)` completeness bound of
`Psi_U'` to `Var(Z*) <= L^2/2` at `h = L`, where

`Z* = sum_a (X_a - mu_a)^2`,  `X_a` the read letter count, `mu_a = E X_a`.

This module formalizes the easy half of that reduction: the mean `E Z* = 29L/300`
(kernel-checked at `h = L`, from the existing `expect_centered_sq` and
`sum_varNoisy_self`), together with the exact one-position moments of the
centred channel factor `eta_i a = 1[Y_i = a] - q_i a` at `epsilon = 1/20`.
The quartic variance input `Var(Z*) <= L^2/2` is **not** proved here; see
`docs/research/lean-506-guard-q2-506.md` for the reduction and the finite
verification, and for the exact list of what is still missing.

No `sorry`, `admit` or `axiom` is used.  Exactly `epsilon = 1/20`; no other
noise rate is considered.
-/

namespace AssemblyP1.Noisy5BLGuardQ2

open Finset
open scoped BigOperators
open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.Noisy5BLGuardRandom
open AssemblyP1.Noisy5BLGuardRandomRepair
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardConc
open AssemblyP1.NoisyReadModel
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.FiniteReadRecovery

noncomputable section

/-! ## The per-read statistic `Z*` and its mean -/

/-- `Z*` of one read: the sum over letters of the squared deviations of the
letter counts from their means. -/
def Zstar {L : ℕ} (S : DNAGenome) (y : DNARead L) : ℝ :=
  ∑ a : DNA, ((readCount y a : ℝ) - mLetter S L a) ^ 2

/-- The expectation of a finite sum is the sum of the expectations. -/
theorem expect_sum {L : ℕ} (S : DNAGenome) (f : DNA → DNARead L → ℝ) :
    AssemblyP1.Noisy5BLGuardRandom.expect S (fun y => ∑ a : DNA, f a y) =
      ∑ a : DNA, AssemblyP1.Noisy5BLGuardRandom.expect S (f a) := by
  unfold AssemblyP1.Noisy5BLGuardRandom.expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- **The mean step**: `E Z* = 29L/300` at `h = L`. -/
theorem expect_Zstar {L : ℕ} (S : DNAGenome) (hSL : S.len = L) :
    AssemblyP1.Noisy5BLGuardRandom.expect S (Zstar (L := L) S) = 29 * (L : ℝ) / 300 := by
  unfold Zstar
  rw [expect_sum]
  have h : ∀ a : DNA, AssemblyP1.Noisy5BLGuardRandom.expect S
      (fun y : DNARead L => ((readCount y a : ℝ) - mLetter S L a) ^ 2) =
      varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) :=
    fun a => expect_centered_sq S a
  simp_rw [h]
  exact sum_varNoisy_self S hSL

/-! ## The one-position centred channel factor `eta` -/

/-- The centred indicator of observing letter `a` at position `i` of a read
drawn through the product channel with clean template `W`. -/
def eta {L : ℕ} (W : DNARead L) (i : Fin L) (a : DNA) (y : DNARead L) : ℝ :=
  (if y i = a then (1 : ℝ) else 0) - baseChannel (1 / 20) (W i) a

/-- The square of a `0/1` indicator is itself. -/
theorem ind {L : ℕ} (y : DNARead L) (i : Fin L) (a : DNA) :
    (if y i = a then (1 : ℝ) else 0) * (if y i = a then (1 : ℝ) else 0) =
      (if y i = a then (1 : ℝ) else 0) := by
  by_cases h : y i = a <;> simp [h]

/-- `eta` has channel mean zero. -/
theorem sum_eta {L : ℕ} (W : DNARead L) (i : Fin L) (a : DNA) :
    (∑ y : DNARead L, readChannel (1 / 20) W y * eta W i a y) = 0 := by
  have hsplit : ∀ y : DNARead L, readChannel (1 / 20) W y * eta W i a y =
      readChannel (1 / 20) W y * (if y i = a then (1 : ℝ) else 0) -
        readChannel (1 / 20) W y * baseChannel (1 / 20) (W i) a := by
    intro y
    unfold eta
    ring
  have h1 : (∑ y : DNARead L, readChannel (1 / 20) W y * (if y i = a then (1 : ℝ) else 0)) =
      baseChannel (1 / 20) (W i) a :=
    AssemblyP1.Noisy5BLGuardRandom.sum_readChannel_indicator W i a
  have h2 : (∑ y : DNARead L, readChannel (1 / 20) W y * baseChannel (1 / 20) (W i) a) =
      baseChannel (1 / 20) (W i) a := by
    rw [← Finset.sum_mul, NoisyReadModel.readChannel_sum, one_mul]
  rw [Finset.sum_congr rfl (fun y _ => hsplit y), Finset.sum_sub_distrib, h1, h2, sub_self]

/-- The channel second moment: `E eta^2 = q (1 - q)`. -/
theorem sum_eta_sq {L : ℕ} (W : DNARead L) (i : Fin L) (a : DNA) :
    (∑ y : DNARead L, readChannel (1 / 20) W y * eta W i a y ^ 2) =
      baseChannel (1 / 20) (W i) a * (1 - baseChannel (1 / 20) (W i) a) := by
  set q := baseChannel (1 / 20) (W i) a with hq
  have hpt : ∀ y : DNARead L, readChannel (1 / 20) W y * eta W i a y ^ 2 =
      readChannel (1 / 20) W y * (if y i = a then (1 : ℝ) else 0) -
        2 * q * (readChannel (1 / 20) W y * (if y i = a then (1 : ℝ) else 0)) +
        q ^ 2 * readChannel (1 / 20) W y := by
    intro y
    unfold eta
    rw [← hq, sub_sq, pow_two (if y i = a then (1 : ℝ) else 0), ind y i a]
    ring
  rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ y : DNARead L, readChannel (1 / 20) W y * (if y i = a then (1 : ℝ) else 0)) =
      q := AssemblyP1.Noisy5BLGuardRandom.sum_readChannel_indicator W i a
  have h2 : (∑ y : DNARead L,
      2 * q * (readChannel (1 / 20) W y * (if y i = a then (1 : ℝ) else 0))) =
      2 * q * q := by
    rw [← Finset.mul_sum, h1]
  have h3 : (∑ y : DNARead L, q ^ 2 * readChannel (1 / 20) W y) = q ^ 2 := by
    rw [← Finset.mul_sum, NoisyReadModel.readChannel_sum, mul_one]
  rw [h1, h2, h3]
  ring

/-- The channel cross moment of two different letters: `E eta_a eta_b = - q_a q_b`. -/
theorem sum_eta_mul {L : ℕ} (W : DNARead L) (i : Fin L) {a b : DNA} (hab : a ≠ b) :
    (∑ y : DNARead L, readChannel (1 / 20) W y * (eta W i a y * eta W i b y)) =
      -(baseChannel (1 / 20) (W i) a * baseChannel (1 / 20) (W i) b) := by
  set qa := baseChannel (1 / 20) (W i) a with hqa
  set qb := baseChannel (1 / 20) (W i) b with hqb
  have hpt : ∀ y : DNARead L, readChannel (1 / 20) W y * (eta W i a y * eta W i b y) =
      readChannel (1 / 20) W y *
          ((if y i = a then (1 : ℝ) else 0) * (if y i = b then (1 : ℝ) else 0)) -
        qb * (readChannel (1 / 20) W y * (if y i = a then (1 : ℝ) else 0)) -
        qa * (readChannel (1 / 20) W y * (if y i = b then (1 : ℝ) else 0)) +
        qa * qb * readChannel (1 / 20) W y := by
    intro y
    unfold eta
    rw [← hqa, ← hqb]
    ring
  rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ y : DNARead L, readChannel (1 / 20) W y *
      ((if y i = a then (1 : ℝ) else 0) * (if y i = b then (1 : ℝ) else 0))) = 0 := by
    have h0 : ∀ y : DNARead L,
        (if y i = a then (1 : ℝ) else 0) * (if y i = b then (1 : ℝ) else 0) = 0 := by
      intro y
      by_cases h : y i = a
      · have hnb : ¬ (y i = b) := fun hb => hab (h ▸ hb)
        rw [ite_eq_left h, ite_eq_right hnb, mul_zero]
      · rw [ite_eq_right h, zero_mul]
    simp_rw [h0, mul_zero, Finset.sum_const_zero]
  have h2 : (∑ y : DNARead L,
      qb * (readChannel (1 / 20) W y * (if y i = a then (1 : ℝ) else 0))) = qb * qa := by
    rw [← Finset.mul_sum, AssemblyP1.Noisy5BLGuardRandom.sum_readChannel_indicator, hqa]
  have h3 : (∑ y : DNARead L,
      qa * (readChannel (1 / 20) W y * (if y i = b then (1 : ℝ) else 0))) = qa * qb := by
    rw [← Finset.mul_sum, AssemblyP1.Noisy5BLGuardRandom.sum_readChannel_indicator, hqb]
  have h4 : (∑ y : DNARead L, qa * qb * readChannel (1 / 20) W y) = qa * qb := by
    rw [← Finset.mul_sum, NoisyReadModel.readChannel_sum, mul_one]
  rw [h1, h2, h3, h4]
  ring

/-- For `0 <= x <= 1`, `x^4 <= x^2`. -/
theorem pow_four_le_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 4 ≤ x ^ 2 := by
  have h2 : x ^ 2 ≤ 1 := by nlinarith
  calc x ^ 4 = (x ^ 2) ^ 2 := by ring
    _ ≤ x ^ 2 := by nlinarith [sq_nonneg x]

/-- The channel fourth moment is at most the second moment:
`E eta^4 <= E eta^2 = q (1 - q)`. -/
theorem sum_eta_pow_four_le {L : ℕ} (W : DNARead L) (i : Fin L) (a : DNA) :
    (∑ y : DNARead L, readChannel (1 / 20) W y * eta W i a y ^ 4) ≤
      baseChannel (1 / 20) (W i) a * (1 - baseChannel (1 / 20) (W i) a) := by
  set q := baseChannel (1 / 20) (W i) a with hq
  have hq0 : 0 ≤ q := baseChannel_nonneg (1 / 20) (by norm_num) (by norm_num) _ _
  have hq1 : q ≤ 1 := by
    have hsum := baseChannel_sum (1 / 20) (W i)
    have hnn : ∀ b : DNA, 0 ≤ baseChannel (1 / 20) (W i) b :=
      fun b => baseChannel_nonneg (1 / 20) (by norm_num) (by norm_num) _ _
    calc q ≤ ∑ b : DNA, baseChannel (1 / 20) (W i) b :=
          Finset.single_le_sum (f := fun b => baseChannel (1 / 20) (W i) b)
            (fun b _ => hnn b) (Finset.mem_univ a)
      _ = 1 := hsum
  have hpt : ∀ y : DNARead L, eta W i a y ^ 4 ≤ eta W i a y ^ 2 := by
    intro y
    unfold eta
    rw [← hq]
    by_cases h : y i = a
    · rw [ite_eq_left h]
      exact pow_four_le_sq (by linarith) (by linarith)
    · rw [ite_eq_right h]
      rw [show ((0 : ℝ) - q) ^ 4 = q ^ 4 by ring,
        show ((0 : ℝ) - q) ^ 2 = q ^ 2 by ring]
      exact pow_four_le_sq hq0 hq1
  have hmul : ∀ y : DNARead L, readChannel (1 / 20) W y * eta W i a y ^ 4 ≤
      readChannel (1 / 20) W y * eta W i a y ^ 2 := by
    intro y
    apply mul_le_mul_of_nonneg_left (hpt y)
    apply Finset.prod_nonneg
    intro j _
    exact baseChannel_nonneg (1 / 20) (by norm_num) (by norm_num) _ _
  calc (∑ y : DNARead L, readChannel (1 / 20) W y * eta W i a y ^ 4)
      ≤ ∑ y : DNARead L, readChannel (1 / 20) W y * eta W i a y ^ 2 :=
        Finset.sum_le_sum (fun y _ => hmul y)
    _ = q * (1 - q) := sum_eta_sq W i a

end

end AssemblyP1.Noisy5BLGuardQ2
