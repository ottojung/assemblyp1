import AssemblyP1.Noisy5BLGuardPsi
import AssemblyP1.Noisy5BLTail
import AssemblyP1.FiniteCategoricalHoeffding

/-!
# Concentration inputs of the random-half length guard `Psi_U'` (#506 milestone 3)

`docs/research/lean-506-guard-psi-506.md` leaves the concentration of the
statistical conjuncts of `Psi_U'` (`(V)`, `(UM)`, `(BND)`, `(Q)`) as explicit
hypotheses.  This module proves them at `h = L` (the completeness regime of the
source notes `docs/research/full-read-bl-guard-repair-506.md` and
`docs/research/full-read-bl-guard-long-506.md`) from the repository's Bernstein
and Hoeffding machinery, and discharges the corresponding hypotheses of
`PsiUc_accept` / `PsiUc_accept_strong`.

The `(S)` conjunct stays an explicit abstract predicate, and the soundness
concentration of the statistical conjuncts for `h > L` is not proved here: the
standalone soundness clause of the imported `(I-VTEST)` is not established
under the contiguous-window model (see the repair note, R-5).  Exactly
`epsilon = 1/20`; no other noise rate is considered.  No `sorry`, `admit` or
`axiom` is used.
-/

namespace AssemblyP1.Noisy5BLGuardConc

open Finset
open scoped BigOperators
open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.Noisy5BLGuardRandom
open AssemblyP1.Noisy5BLGuardRandomRepair
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLUpperConcentration
open AssemblyP1.Noisy5BLStatistic
open AssemblyP1.NoisyReadModel
open AssemblyP1.Noisy5AdjacentLower
open AssemblyP1.FiniteReadRecovery
open AssemblyP1.FiniteBoundedDifferences
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.PopulationReduction

noncomputable section

/-! ## Reusable expectation algebra for the finite read law -/

theorem expect_sub {L : ℕ} (S : DNAGenome) (f g : DNARead L → ℝ) :
    AssemblyP1.Noisy5BLGuardRandom.expect S (fun y => f y - g y) =
      AssemblyP1.Noisy5BLGuardRandom.expect S f -
        AssemblyP1.Noisy5BLGuardRandom.expect S g := by
  unfold AssemblyP1.Noisy5BLGuardRandom.expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

theorem expect_add {L : ℕ} (S : DNAGenome) (f g : DNARead L → ℝ) :
    AssemblyP1.Noisy5BLGuardRandom.expect S (fun y => f y + g y) =
      AssemblyP1.Noisy5BLGuardRandom.expect S f +
        AssemblyP1.Noisy5BLGuardRandom.expect S g := by
  unfold AssemblyP1.Noisy5BLGuardRandom.expect
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem expect_mul_const {L : ℕ} (S : DNAGenome) (f : DNARead L → ℝ) (c : ℝ) :
    AssemblyP1.Noisy5BLGuardRandom.expect S (fun y => c * f y) =
      c * AssemblyP1.Noisy5BLGuardRandom.expect S f := by
  unfold AssemblyP1.Noisy5BLGuardRandom.expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem expect_const {L : ℕ} (S : DNAGenome) (c : ℝ) :
    AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S (fun _ => c) = c := by
  have hp := noisy5Law_isPmf S L
  unfold AssemblyP1.Noisy5BLGuardRandom.expect
  rw [← Finset.sum_mul, hp.2, one_mul]

/-! ## `Varhat`: centring, decomposition and mean -/

/-- The deviations of the read counts from their empirical mean sum to zero. -/
theorem sum_readCount_sub_Xbar {L n : ℕ} (hn : 0 < n) (r : Fin n → DNARead L) (a : DNA) :
    (∑ i : Fin n, ((readCount (r i) a : ℝ) - Xbar r a)) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  simp only [Xbar]
  rw [Finset.sum_sub_distrib]
  have hconst : (∑ _i : Fin n, (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)) =
      (n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst]
  field_simp
  ring

/-- `Varhat` is the mean square about an arbitrary centre minus the squared
distance of the empirical mean from it. -/
theorem Varhat_eq {L n : ℕ} (hn : 0 < n) (r : Fin n → DNARead L) (a : DNA) (m : ℝ) :
    Varhat r a =
      (1 / (n : ℝ)) * ∑ i : Fin n, ((readCount (r i) a : ℝ) - m) ^ 2 -
        (Xbar r a - m) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hsum := sum_readCount_sub_Xbar hn r a
  have hsplit : ∀ i : Fin n, ((readCount (r i) a : ℝ) - m) =
      ((readCount (r i) a : ℝ) - Xbar r a) + (Xbar r a - m) := fun i => by ring
  simp_rw [hsplit, add_sq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcross : (∑ i : Fin n, 2 * ((readCount (r i) a : ℝ) - Xbar r a) * (Xbar r a - m)) =
      2 * (Xbar r a - m) * ∑ i : Fin n, ((readCount (r i) a : ℝ) - Xbar r a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hcross, hsum]
  have hconst : (∑ _i : Fin n, (Xbar r a - m) ^ 2) = (n : ℝ) * (Xbar r a - m) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst]
  unfold Varhat
  field_simp
  ring

/-- Dropping the nonnegative centring correction gives the mean-square form. -/
theorem Varhat_le_mean_sq {L n : ℕ} (hn : 2 ≤ n) (r : Fin n → DNARead L) (a : DNA) (m : ℝ) :
    Varhat r a ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ((readCount (r i) a : ℝ) - m) ^ 2 := by
  rw [Varhat_eq (by omega) r a m]
  have : (0 : ℝ) ≤ (Xbar r a - m) ^ 2 := sq_nonneg _
  linarith

/-- `Varhat` is the divisor-`n` statistic, `(n-1)/n` times the unbiased `Vhat`. -/
theorem Varhat_eq_ratio_Vhat {L n : ℕ} (hn : 2 ≤ n) (r : Fin n → DNARead L) (a : DNA) :
    Varhat r a = (((n : ℝ) - 1) / (n : ℝ)) * Vhat r a := by
  unfold Varhat Vhat
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  field_simp

/-- The mean of the `(V)` statistic: `E[Varhat_a] = (n-1)/n Var(X_a)`. -/
theorem avg_Varhat {L n : ℕ} (S : DNAGenome) (hn : 2 ≤ n) (a : DNA) :
    avg (noisy5Law S L) n (fun r : Fin n → DNARead L => Varhat r a) =
      (((n : ℝ) - 1) / (n : ℝ)) *
        varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) := by
  have h : (fun r : Fin n → DNARead L => Varhat r a) =
      fun r => (((n : ℝ) - 1) / (n : ℝ)) * Vhat r a := by
    funext r
    exact Varhat_eq_ratio_Vhat hn r a
  rw [h]
  rw [avg_mul, avg_Vhat S hn a]

/-!
## Variance of a letter count at `h = L`

At truth length equal to the read length every window is a rotation of the
genome, so the window variance vanishes and `Var(X_a) <= 171 L / 3600`.
-/

theorem varWindow_le_Wblock {L : ℕ} (S : DNAGenome) (a : DNA) :
    varWindow S (fun t => (readCount (S.window L t) a : ℝ)) ≤ Wblock S L := by
  rw [← sum_varWindow_eq_Wblock]
  exact Finset.single_le_sum
    (fun b _ => varWindow_nonneg S (fun t => (readCount (S.window L t) b : ℝ)))
    (Finset.mem_univ a)

theorem Wblock_eq_zero_of_len_eq {L : ℕ} (S : DNAGenome) (hSL : S.len = L) :
    Wblock S L = 0 := by
  rw [← hSL]
  exact Wblock_self S

/-- At `h = L`, every letter count has variance at most `171 L / 3600`. -/
theorem varNoisy_le_self {L : ℕ} (S : DNAGenome) (hSL : S.len = L) (a : DNA) :
    varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) ≤
      171 * (L : ℝ) / 3600 := by
  have hW0 : Wblock S L = 0 := Wblock_eq_zero_of_len_eq S hSL
  have hW : varWindow S (fun t => (readCount (S.window L t) a : ℝ)) ≤ 0 := by
    rw [← hW0]
    exact varWindow_le_Wblock S a
  have hvar2 : lam5 ^ 2 * varWindow S (fun t => (readCount (S.window L t) a : ℝ)) ≤ 0 := by
    have h0 : (0 : ℝ) ≤ lam5 ^ 2 := sq_nonneg _
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 hW]
  have hp : genomeFreq S a ≤ 1 := genomeFreq_le_one S a
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [varNoisy_eq]
  have h1 : 112 * (L : ℝ) * genomeFreq S a / 3600 ≤ 112 * (L : ℝ) / 3600 := by
    have : 112 * (L : ℝ) * genomeFreq S a ≤ 112 * (L : ℝ) * 1 := by
      apply mul_le_mul_of_nonneg_left hp (by positivity)
    linarith
  linarith

/-- The mean square of the centred letter count is the variance of the count. -/
theorem expect_centered_sq {L : ℕ} (S : DNAGenome) (a : DNA) :
    AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
        (fun y : DNARead L => ((readCount y a : ℝ) - mLetter S L a) ^ 2) =
      varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) := by
  have hm : AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
      (fun y : DNARead L => (readCount y a : ℝ)) = mLetter S L a :=
    expect_readCount_eq_mLetter S L a
  have hsq : AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
      (fun y : DNARead L => ((readCount y a : ℝ) - mLetter S L a) ^ 2) =
      AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
        (fun y : DNARead L => (readCount y a : ℝ) ^ 2) -
        (mLetter S L a) ^ 2 := by
    have hpt : ∀ y : DNARead L,
        ((readCount y a : ℝ) - mLetter S L a) ^ 2 =
          (readCount y a : ℝ) ^ 2 - 2 * mLetter S L a * (readCount y a : ℝ) +
            (mLetter S L a) ^ 2 := fun y => by ring
    simp_rw [hpt]
    rw [expect_add, expect_sub, expect_mul_const, expect_const, hm]
    ring
  rw [hsq]
  unfold varNoisy
  rw [hm]

/-- The centred letter count has fourth moment at most `L^2` times its
variance: `|X_a - E X_a| <= L` pointwise. -/
theorem expect_centered_fourth_le {L : ℕ} (S : DNAGenome) (a : DNA) :
    AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
        (fun y : DNARead L => ((readCount y a : ℝ) - mLetter S L a) ^ 4) ≤
      (L : ℝ) ^ 2 *
        varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) := by
  have hpt : ∀ y : DNARead L, ((readCount y a : ℝ) - mLetter S L a) ^ 4 ≤
      (L : ℝ) ^ 2 * ((readCount y a : ℝ) - mLetter S L a) ^ 2 := by
    intro y
    have h1 : 0 ≤ (readCount y a : ℝ) := Nat.cast_nonneg _
    have h2 : (readCount y a : ℝ) ≤ (L : ℝ) := by exact_mod_cast readCount_le y a
    have h3 : 0 ≤ mLetter S L a := mLetter_nonneg S L a
    have h4 : mLetter S L a ≤ (L : ℝ) := mLetter_le S L a
    have h5 : |(readCount y a : ℝ) - mLetter S L a| ≤ (L : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    have h6 : ((readCount y a : ℝ) - mLetter S L a) ^ 2 ≤ (L : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h5 2
    nlinarith [h6, sq_nonneg ((readCount y a : ℝ) - mLetter S L a)]
  calc AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
        (fun y : DNARead L => ((readCount y a : ℝ) - mLetter S L a) ^ 4)
      ≤ AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
          (fun y : DNARead L => (L : ℝ) ^ 2 * ((readCount y a : ℝ) - mLetter S L a) ^ 2) := by
        unfold AssemblyP1.Noisy5BLGuardRandom.expect
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (hpt y) ((noisy5Law_isPmf S L).1 y)
    _ = (L : ℝ) ^ 2 * AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
          (fun y : DNARead L => ((readCount y a : ℝ) - mLetter S L a) ^ 2) :=
        expect_mul_const S _ _
    _ = (L : ℝ) ^ 2 *
        varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) := by
        rw [expect_centered_sq]

/-- The centred square minus its mean has second moment at most `L^2` times
the variance of the count. -/
theorem expect_centered_sq_sub_var_sq_le {L : ℕ} (S : DNAGenome) (a : DNA) :
    AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
        (fun y : DNARead L =>
          (((readCount y a : ℝ) - mLetter S L a) ^ 2 -
            varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ))) ^ 2) ≤
      (L : ℝ) ^ 2 *
        varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) := by
  set σ2 := varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) with hσ2
  have hmean : AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
      (fun y : DNARead L => ((readCount y a : ℝ) - mLetter S L a) ^ 2) = σ2 :=
    expect_centered_sq S a
  have hσ2nn : 0 ≤ σ2 := by
    rw [hσ2]
    have h := sum_pmf_sq_sub_sq (noisy5Law S L) (noisy5Law_isPmf S L)
      (fun y : DNARead L => (readCount y a : ℝ))
    simp only [varNoisy, AssemblyP1.Noisy5BLGuardRandom.expect] at h ⊢
    rw [h]
    exact Finset.sum_nonneg (fun w _ => mul_nonneg ((noisy5Law_isPmf S L).1 w) (sq_nonneg _))
  have hexp : AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
        (fun y : DNARead L =>
          (((readCount y a : ℝ) - mLetter S L a) ^ 2 - σ2) ^ 2) =
      AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
          (fun y : DNARead L => ((readCount y a : ℝ) - mLetter S L a) ^ 4) - σ2 ^ 2 := by
    have hpt : ∀ y : DNARead L,
        (((readCount y a : ℝ) - mLetter S L a) ^ 2 - σ2) ^ 2 =
          ((readCount y a : ℝ) - mLetter S L a) ^ 4 -
            2 * σ2 * ((readCount y a : ℝ) - mLetter S L a) ^ 2 + σ2 ^ 2 :=
      fun y => by ring
    simp_rw [hpt]
    rw [expect_add, expect_sub, expect_mul_const, expect_const, hmean]
    ring
  rw [hexp]
  have h4 := expect_centered_fourth_le (L := L) S a
  rw [← hσ2] at h4
  nlinarith [mul_nonneg hσ2nn hσ2nn]

/-! ## Finite union bound -/

/-- Union bound over a finite index set.  The decidability instance of the
left-hand event is explicit so that the statement can be matched to a caller's
already elaborated goal (all such instances are equal). -/
theorem eventProb_exists_le {W : Type*} [Fintype W] {ι : Type*} (p : W → ℝ)
    (hp : IsPmf p) (n : ℕ) (s : Finset ι) (E : ι → (Fin n → W) → Prop)
    [∀ i, DecidablePred (E i)] (d : DecidablePred (fun r => ∃ i ∈ s, E i r)) :
    @eventProb W _ p n (fun r => ∃ i ∈ s, E i r) d ≤ ∑ i ∈ s, eventProb p n (E i) := by
  classical
  unfold eventProb at *
  calc (∑ r : Fin n → W,
        (if ∃ i ∈ s, E i r then tupleLikelihood p n r else 0))
      ≤ ∑ r : Fin n → W, ∑ i ∈ s, (if E i r then tupleLikelihood p n r else 0) := by
        apply Finset.sum_le_sum
        intro r _
        by_cases h : ∃ i ∈ s, E i r
        · rw [ite_eq_left h]
          have hle : (1 : ℝ) ≤ ∑ i ∈ s, (if E i r then (1 : ℝ) else 0) := by
            obtain ⟨i, hi, hEi⟩ := h
            have h1 : (if E i r then (1 : ℝ) else 0) = 1 := by rw [ite_eq_left hEi]
            have h2 := Finset.single_le_sum
              (f := fun i => (if E i r then (1 : ℝ) else 0))
              (fun j _ => by positivity) hi
            rwa [h1] at h2
          have hnk := tupleLikelihood_nonneg p n r hp.1
          have hterm : ∀ i : ι, (if E i r then tupleLikelihood p n r else 0) =
              tupleLikelihood p n r * (if E i r then (1 : ℝ) else 0) := by
            intro i
            by_cases h : E i r <;> simp [h]
          simp_rw [hterm, ← Finset.mul_sum]
          nlinarith
        · rw [ite_eq_right h]
          exact Finset.sum_nonneg (fun i _ => by
            by_cases h : E i r <;> simp [h, tupleLikelihood_nonneg p n r hp.1])
    _ = ∑ i ∈ s, eventProb p n (E i) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        unfold eventProb
        rfl

/-- The sum over the four letters of a constant. -/
theorem sum_DNA_const (c : ℝ) : (∑ _a : DNA, c) = 4 * c := by
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card DNA = 4 from by decide,
    nsmul_eq_mul]
  norm_num

theorem four_mul_half_pow (u : ℕ) : 4 * (1 / 2 : ℝ) ^ (u + 4) = (1 / 2 : ℝ) ^ (u + 2) := by
  rw [show u + 4 = (u + 2) + 2 by omega, pow_add]
  norm_num
  ring

/-!
## `(V)`: concentration of the divisor-`n` variance statistic at `h = L`

The source test is guard2's `(V)` at exponent `u+2` with
`Var_hat_a = (1/n) ∑ (X_{i,a} - Xbar_a)^2` and threshold
`V_a(g) + tau(n,u+2)`, `tau(n,v) = 6L sqrt(0.05 L v/n)`
(`docs/research/full-read-bl-guard2-506.md` Section 3.1, imported as
`(I-VTEST)` in the strong note and re-audited as `(I-VC)` completeness only in
the long note).  At `h = L` and `g` with the letter counts of `S`, the
threshold centre is exactly `Var(X_a)`, and the statistic concentrates with
failure `2^{-(u+4)}` per letter at `n >= 2^28 L (u+2+ln L)`.
-/

/-- At `h = L`, if `g` has the letter counts of `S` then the `(V)` candidate
value is the true variance of the letter count. -/
theorem Va_eq_varNoisy {L : ℕ} (S : DNAGenome) (hSL : S.len = L) (g : DNARead L)
    (hg : ∀ a, readCount g a = genomeCount S a) (a : DNA) :
    Va g a = varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) := by
  have hW0 : Wblock S L = 0 := Wblock_eq_zero_of_len_eq S hSL
  have hW : varWindow S (fun t => (readCount (S.window L t) a : ℝ)) ≤ 0 := by
    rw [← hW0]
    exact varWindow_le_Wblock S a
  have hWz : varWindow S (fun t => (readCount (S.window L t) a : ℝ)) = 0 :=
    le_antisymm hW (varWindow_nonneg S _)
  have hfreq : genomeFreq S a = (readCount g a : ℝ) / (L : ℝ) := by
    rw [hg a, genomeFreq, hSL]
  have hc : readCount g a ≤ L := readCount_le g a
  rw [varNoisy_eq, hWz, mul_zero, add_zero, hfreq]
  unfold Va
  rw [Nat.cast_sub hc]
  have hL0 : (L : ℝ) ≠ 0 := by
    have hLpos : (0 : ℝ) < L := by
      rw [← hSL]
      exact_mod_cast S.len_pos
    linarith
  field_simp
  ring

/-- The exponent of the `(V)` Bernstein bound is at least `(u+4) ln 2` at the
`2^28` sample threshold. -/
theorem V_exponent_core {L n u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2 + Real.log (L : ℝ)) ≤ (n : ℝ)) :
    ((u : ℝ) + 4) * Real.log 2 ≤
      (n : ℝ) * (tauV L n (u + 2) / 2) ^ 2 /
        (2 * (171 * (L : ℝ) ^ 3 / 3600) + 2 * (L : ℝ) ^ 2 * (tauV L n (u + 2) / 2) / 3) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hn0 : (0 : ℝ) < n := by
    have h1 : (0 : ℝ) < (2 : ℝ) ^ 28 * (L : ℝ) := by positivity
    have h2 : (0 : ℝ) < (u : ℝ) + 2 + Real.log (L : ℝ) := by
      have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
      linarith
    nlinarith [mul_pos h1 h2]
  have hu3 : (3 : ℝ) ≤ u := by exact_mod_cast hu
  -- the square root bound
  have hs : Real.sqrt (0.05 * (L : ℝ) * ((u : ℝ) + 2) / (n : ℝ)) ≤ 1 / 70000 := by
    have hfrac : 0.05 * (L : ℝ) * ((u : ℝ) + 2) / (n : ℝ) ≤ (1 / 70000) ^ 2 := by
      rw [div_le_iff₀ hn0]
      have hlog : 0 ≤ Real.log (L : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
      have hL' : (0 : ℝ) < (L : ℝ) := hL0
      have hu' : (0 : ℝ) < (u : ℝ) + 2 := by linarith
      have hnL : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2) ≤ (n : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hnth (le_of_lt hL')
        have h' : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2 + Real.log (L : ℝ)) * (L : ℝ) =
            (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2) * (L : ℝ) +
              (2 : ℝ) ^ 28 * (L : ℝ) * Real.log (L : ℝ) * (L : ℝ) := by ring
        nlinarith [hnth, mul_nonneg (mul_nonneg (by positivity) (le_of_lt hL')) hlog,
          mul_pos hL' hu']
      have hcoef : 0.05 ≤ (1 / 70000) ^ 2 * (2 : ℝ) ^ 28 := by norm_num
      nlinarith [mul_nonneg (le_of_lt hL') (le_of_lt hu'), hcoef, hnL]
    calc Real.sqrt (0.05 * (L : ℝ) * ((u : ℝ) + 2) / (n : ℝ))
        ≤ Real.sqrt ((1 / 70000) ^ 2) := Real.sqrt_le_sqrt hfrac
      _ = 1 / 70000 := Real.sqrt_sq (by norm_num)
  have hden : 171 / 1800 + 2 * Real.sqrt (0.05 * (L : ℝ) * ((u : ℝ) + 2) / (n : ℝ)) ≤
      171 / 1800 + 1 / 35000 := by linarith
  -- the ratio identity
  have hratio : (n : ℝ) * (tauV L n (u + 2) / 2) ^ 2 /
        (2 * (171 * (L : ℝ) ^ 3 / 3600) + 2 * (L : ℝ) ^ 2 * (tauV L n (u + 2) / 2) / 3) =
      0.45 * ((u : ℝ) + 2) /
        (171 / 1800 + 2 * Real.sqrt (0.05 * (L : ℝ) * ((u : ℝ) + 2) / (n : ℝ))) := by
    have hsq : (6 * (L : ℝ) *
        Real.sqrt (0.05 * (L : ℝ) * ((u + 2 : ℕ) : ℝ) / (n : ℝ)) / 2) ^ 2 =
        9 * (L : ℝ) ^ 2 * (0.05 * (L : ℝ) * ((u + 2 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
      ring
    have hL3 : (L : ℝ) ^ 3 ≠ 0 := by positivity
    have hn' : (n : ℝ) ≠ 0 := ne_of_gt hn0
    have hupos : (0 : ℝ) < ((u + 2 : ℕ) : ℝ) := by positivity
    have hden' : (171 / 1800 + 2 * Real.sqrt (0.05 * (L : ℝ) * ((u + 2 : ℕ) : ℝ) / (n : ℝ))) ≠ 0 := by
      have h1 : 0 ≤ 2 * Real.sqrt (0.05 * (L : ℝ) * ((u + 2 : ℕ) : ℝ) / (n : ℝ)) :=
        mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (Real.sqrt_nonneg _)
      linarith
    have hden0 : (2 * (171 * (L : ℝ) ^ 3 / 3600) +
        2 * (L : ℝ) ^ 2 * (6 * (L : ℝ) *
          Real.sqrt (0.05 * (L : ℝ) * ((u + 2 : ℕ) : ℝ) / (n : ℝ)) / 2) / 3) ≠ 0 := by
      have h1 : 0 ≤ 2 * (L : ℝ) ^ 2 * (6 * (L : ℝ) *
          Real.sqrt (0.05 * (L : ℝ) * ((u + 2 : ℕ) : ℝ) / (n : ℝ)) / 2) / 3 := by
        have hs0 : 0 ≤ Real.sqrt (0.05 * (L : ℝ) * ((u + 2 : ℕ) : ℝ) / (n : ℝ)) :=
          Real.sqrt_nonneg _
        positivity
      have h2 : (0 : ℝ) < 2 * (171 * (L : ℝ) ^ 3 / 3600) := by positivity
      linarith
    unfold tauV
    rw [hsq]
    push_cast
    field_simp
    ring
  rw [hratio]
  -- numeric comparison
  have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hmain : ((u : ℝ) + 4) * Real.log 2 ≤
      0.45 * ((u : ℝ) + 2) / (171 / 1800 + 1 / 35000) := by
    have h1 : ((u : ℝ) + 4) * Real.log 2 ≤ ((u : ℝ) + 4) * (7 / 10) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    have h2 : ((u : ℝ) + 4) ≤ (7 / 5) * ((u : ℝ) + 2) := by linarith
    have h3 : (7 / 10 : ℝ) * (7 / 5) ≤ 0.45 / (171 / 1800 + 1 / 35000) := by norm_num
    have h4 : ((u : ℝ) + 4) * (7 / 10) ≤ ((7 / 5) * ((u : ℝ) + 2)) * (7 / 10) := by
      apply mul_le_mul_of_nonneg_right h2 (by norm_num)
    have h5 : ((7 / 5) * ((u : ℝ) + 2)) * (7 / 10) ≤
        (0.45 / (171 / 1800 + 1 / 35000)) * ((u : ℝ) + 2) := by
      rw [show ((7 / 5) * ((u : ℝ) + 2)) * (7 / 10) =
        ((7 / 10) * (7 / 5)) * ((u : ℝ) + 2) by ring]
      exact mul_le_mul_of_nonneg_right h3 (by linarith [Nat.cast_nonneg (α := ℝ) u])
    have h6 : (0.45 / (171 / 1800 + 1 / 35000)) * ((u : ℝ) + 2) =
        0.45 * ((u : ℝ) + 2) / (171 / 1800 + 1 / 35000) := by ring
    linarith
  refine hmain.trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- Classical decidability of the `(V)` conjunct. -/
instance decidablePred_Vconj {L n : ℕ} (v : ℕ) (g : DNARead L) :
    DecidablePred (Vconj (L := L) (n := n) v g) :=
  fun _ => Classical.propDecidable _

/-- Completeness concentration of the `(V)` conjunct at `h = L`: at
`n >= 2^28 L (u+2+ln L)` and `g` with the letter counts of the truth, the
variance test rejects with probability at most `2^{-(u+2)}`. -/
theorem Vconj_tail {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L) (hL : 2 ≤ L)
    (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2 + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (hg : ∀ a, readCount g a = genomeCount S a) :
    eventProb (noisy5Law S L) n (fun r => ¬ Vconj (u + 2) g r) ≤ (1 / 2 : ℝ) ^ (u + 2) := by
  classical
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hnpos : (0 : ℝ) < n := by
    have h1 : (0 : ℝ) < (2 : ℝ) ^ 28 * (L : ℝ) := by
      have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      positivity
    have h2 : (0 : ℝ) < (u : ℝ) + 2 + Real.log (L : ℝ) := by
      have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
      linarith
    nlinarith [mul_pos h1 h2]
  have htau_pos : 0 < tauV L n (u + 2) := by
    unfold tauV
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hs : 0 < 0.05 * (L : ℝ) * ((u + 2 : ℕ) : ℝ) / (n : ℝ) := by
      apply div_pos _ hnpos
      have hu0 : (0 : ℝ) < ((u + 2 : ℕ) : ℝ) := by positivity
      positivity
    have h1 : 0 < Real.sqrt (0.05 * (L : ℝ) * ((u + 2 : ℕ) : ℝ) / (n : ℝ)) :=
      Real.sqrt_pos.mpr hs
    have h2 : 0 < 6 * (L : ℝ) := by positivity
    exact mul_pos h2 h1
  have hletter : ∀ a : DNA,
      eventProb (noisy5Law S L) n (fun r => Va g a + tauV L n (u + 2) < Varhat r a) ≤
        (1 / 2 : ℝ) ^ (u + 4) := by
    intro a
    set σ2 := varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) with hσ2
    set m := mLetter S L a with hm
    have hva : Va g a = σ2 := Va_eq_varNoisy S hSL g hg a
    have hsq := expect_centered_sq (L := L) S a
    rw [← hσ2, ← hm] at hsq
    have hmean : AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
        (fun y : DNARead L => ((readCount y a : ℝ) - m) ^ 2 - σ2) = 0 := by
      rw [expect_sub, hsq, expect_const]
      ring
    have hσ0 : 0 ≤ σ2 := by
      rw [hσ2]
      have h := sum_pmf_sq_sub_sq (noisy5Law S L) (noisy5Law_isPmf S L)
        (fun y : DNARead L => (readCount y a : ℝ))
      simp only [varNoisy, AssemblyP1.Noisy5BLGuardRandom.expect] at h ⊢
      rw [h]
      exact Finset.sum_nonneg (fun w _ => mul_nonneg ((noisy5Law_isPmf S L).1 w) (sq_nonneg _))
    have hσle : σ2 ≤ 171 * (L : ℝ) / 3600 := by
      rw [hσ2]
      exact varNoisy_le_self S hSL a
    have hvar : (∑ y : DNARead L, noisy5Law S L y *
        (((readCount y a : ℝ) - m) ^ 2 - σ2) ^ 2) ≤ 171 * (L : ℝ) ^ 3 / 3600 := by
      have h4 := expect_centered_sq_sub_var_sq_le (L := L) S a
      rw [← hσ2, ← hm] at h4
      have hL2 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
      calc (∑ y : DNARead L, noisy5Law S L y *
            (((readCount y a : ℝ) - m) ^ 2 - σ2) ^ 2)
          = AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
              (fun y : DNARead L => (((readCount y a : ℝ) - m) ^ 2 - σ2) ^ 2) := rfl
        _ ≤ (L : ℝ) ^ 2 * σ2 := h4
        _ ≤ (L : ℝ) ^ 2 * (171 * (L : ℝ) / 3600) := by gcongr
        _ = 171 * (L : ℝ) ^ 3 / 3600 := by ring
    have hY : ∀ y : DNARead L, |((readCount y a : ℝ) - m) ^ 2 - σ2| ≤ (L : ℝ) ^ 2 := by
      intro y
      have h1 : 0 ≤ (readCount y a : ℝ) := Nat.cast_nonneg _
      have h2 : (readCount y a : ℝ) ≤ (L : ℝ) := by exact_mod_cast readCount_le y a
      have h3 : 0 ≤ m := by rw [hm]; exact mLetter_nonneg S L a
      have h4 : m ≤ (L : ℝ) := by rw [hm]; exact mLetter_le S L a
      have h5 : |(readCount y a : ℝ) - m| ≤ (L : ℝ) := by
        rw [abs_le]
        constructor <;> linarith
      have hx2 : ((readCount y a : ℝ) - m) ^ 2 ≤ (L : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h5 2
      have hσ2le : σ2 ≤ (L : ℝ) ^ 2 := by
        have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
        have h2 : 171 * (L : ℝ) / 3600 ≤ (L : ℝ) ^ 2 := by
          have h3 : (171 : ℝ) / 3600 ≤ L := by linarith
          have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (L : ℝ))
          calc 171 * (L : ℝ) / 3600 = (171 / 3600) * (L : ℝ) := by ring
            _ ≤ (L : ℝ) * (L : ℝ) := h4
            _ = (L : ℝ) ^ 2 := by ring
        linarith
      have hx0 : 0 ≤ ((readCount y a : ℝ) - m) ^ 2 := sq_nonneg _
      rw [abs_le]
      constructor <;> linarith
    have hmono : eventProb (noisy5Law S L) n
        (fun r => Va g a + tauV L n (u + 2) < Varhat r a) ≤
        eventProb (noisy5Law S L) n
          (fun r => (n : ℝ) * (tauV L n (u + 2) / 2) ≤
            ∑ i : Fin n, (((readCount (r i) a : ℝ) - m) ^ 2 - σ2)) := by
      apply AssemblyP1.DirectSpectrumRecovery.eventProb_mono _ hp n
      intro r hr
      have h1 : Varhat r a = (1 / (n : ℝ)) *
            ∑ i : Fin n, ((readCount (r i) a : ℝ) - m) ^ 2 - (Xbar r a - m) ^ 2 :=
        Varhat_eq (by omega) r a m
      have h2 : σ2 + tauV L n (u + 2) <
          (1 / (n : ℝ)) * ∑ i : Fin n, ((readCount (r i) a : ℝ) - m) ^ 2 := by
        rw [hva] at hr
        nlinarith [sq_nonneg (Xbar r a - m)]
      have hsum : (∑ i : Fin n, (((readCount (r i) a : ℝ) - m) ^ 2 - σ2)) =
          (∑ i : Fin n, ((readCount (r i) a : ℝ) - m) ^ 2) - (n : ℝ) * σ2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hsum]
      have hn1 : (0 : ℝ) < n := hnpos
      have hmul : (n : ℝ) * (σ2 + tauV L n (u + 2)) <
          ∑ i : Fin n, ((readCount (r i) a : ℝ) - m) ^ 2 := by
        have h := mul_lt_mul_of_pos_left h2 hn1
        have he : (n : ℝ) * ((1 / (n : ℝ)) *
            ∑ i : Fin n, ((readCount (r i) a : ℝ) - m) ^ 2) =
            ∑ i : Fin n, ((readCount (r i) a : ℝ) - m) ^ 2 := by
          field_simp
        linarith [h, he]
      nlinarith [hmul, htau_pos]
    have hbern := AssemblyP1.Noisy5BLTail.bernstein_one_sided (noisy5Law S L)
      (fun y : DNARead L => ((readCount y a : ℝ) - m) ^ 2 - σ2) hp hmean
      ((L : ℝ) ^ 2) (171 * (L : ℝ) ^ 3 / 3600) (by positivity) hY hvar n
      (tauV L n (u + 2) / 2) (by linarith [htau_pos])
    refine hmono.trans (hbern.trans ?_)
    have hcore := V_exponent_core hL hu hnth
    have hexp : (1 / 2 : ℝ) ^ (u + 4) =
        Real.exp (-(((u : ℝ) + 4) * Real.log 2)) := by
      rw [half_pow_eq_exp]
      congr 1
      push_cast
      ring
    rw [hexp]
    show Real.exp (-↑n * (tauV L n (u + 2) / 2) ^ 2 /
        (2 * (171 * (L : ℝ) ^ 3 / 3600) + 2 * (L : ℝ) ^ 2 * (tauV L n (u + 2) / 2) / 3)) ≤
      Real.exp (-(((u : ℝ) + 4) * Real.log 2))
    apply Real.exp_le_exp.mpr
    have hcore' : -↑n * (tauV L n (u + 2) / 2) ^ 2 /
          (2 * (171 * (L : ℝ) ^ 3 / 3600) + 2 * (L : ℝ) ^ 2 * (tauV L n (u + 2) / 2) / 3) ≤
        -(((u : ℝ) + 4) * Real.log 2) := by
      have h := neg_le_neg hcore
      have e2 : -↑n * (tauV L n (u + 2) / 2) ^ 2 /
          (2 * (171 * (L : ℝ) ^ 3 / 3600) + 2 * (L : ℝ) ^ 2 * (tauV L n (u + 2) / 2) / 3) =
          -(↑n * (tauV L n (u + 2) / 2) ^ 2 /
            (2 * (171 * (L : ℝ) ^ 3 / 3600) + 2 * (L : ℝ) ^ 2 * (tauV L n (u + 2) / 2) / 3)) := by
        ring
      rw [e2]
      exact h
    exact hcore'

  have hunion : eventProb (noisy5Law S L) n (fun r => ¬ Vconj (u + 2) g r) ≤
      ∑ a : DNA, eventProb (noisy5Law S L) n
        (fun r => Va g a + tauV L n (u + 2) < Varhat r a) := by
    unfold eventProb
    calc (∑ r : Fin n → DNARead L,
          (if ¬ Vconj (u + 2) g r then tupleLikelihood (noisy5Law S L) n r else 0))
        ≤ ∑ r : Fin n → DNARead L, ∑ a : DNA,
            (if Va g a + tauV L n (u + 2) < Varhat r a then
              tupleLikelihood (noisy5Law S L) n r else 0) := by
          apply Finset.sum_le_sum
          intro r _
          by_cases h : ¬ Vconj (u + 2) g r
          · rw [ite_eq_left h]
            have hex : ∃ a : DNA, Va g a + tauV L n (u + 2) < Varhat r a := by
              unfold Vconj at h
              push Not at h
              exact h
            obtain ⟨a0, ha0⟩ := hex
            have hle : (1 : ℝ) ≤
                ∑ a : DNA, (if Va g a + tauV L n (u + 2) < Varhat r a then (1 : ℝ) else 0) := by
              have h1 : (if Va g a0 + tauV L n (u + 2) < Varhat r a0 then (1 : ℝ) else 0) = 1 := by
                rw [ite_eq_left ha0]
              have h2 := Finset.single_le_sum
                (f := fun a : DNA =>
                  (if Va g a + tauV L n (u + 2) < Varhat r a then (1 : ℝ) else 0))
                (fun a _ => by positivity) (Finset.mem_univ a0)
              rwa [h1] at h2
            have hterm : ∀ a : DNA,
                (if Va g a + tauV L n (u + 2) < Varhat r a then
                  tupleLikelihood (noisy5Law S L) n r else 0) =
                tupleLikelihood (noisy5Law S L) n r *
                  (if Va g a + tauV L n (u + 2) < Varhat r a then (1 : ℝ) else 0) := by
              intro a
              by_cases ha : Va g a + tauV L n (u + 2) < Varhat r a <;> simp [ha]
            simp_rw [hterm, ← Finset.mul_sum]
            have hnk := tupleLikelihood_nonneg (noisy5Law S L) n r hp.1
            nlinarith
          · rw [ite_eq_right h]
            apply Finset.sum_nonneg
            intro a _
            by_cases ha : Va g a + tauV L n (u + 2) < Varhat r a <;>
              simp [ha, tupleLikelihood_nonneg (noisy5Law S L) n r hp.1]
      _ = ∑ a : DNA, ∑ r : Fin n → DNARead L,
            (if Va g a + tauV L n (u + 2) < Varhat r a then
              tupleLikelihood (noisy5Law S L) n r else 0) := Finset.sum_comm
  refine hunion.trans ?_
  calc (∑ a : DNA, eventProb (noisy5Law S L) n
        (fun r => Va g a + tauV L n (u + 2) < Varhat r a))
      ≤ ∑ _a : DNA, (1 / 2 : ℝ) ^ (u + 4) := Finset.sum_le_sum (fun a _ => hletter a)
    _ = 4 * (1 / 2 : ℝ) ^ (u + 4) := sum_DNA_const _
    _ = (1 / 2 : ℝ) ^ (u + 2) := four_mul_half_pow u

/-- Classical decidability of the `(UM)` conjunct. -/
instance decidablePred_UMconj {L n : ℕ} (u : ℕ) (g : DNARead L) :
    DecidablePred (UMconj (L := L) (n := n) u g) :=
  fun _ => Classical.propDecidable _

/-- The `(UM)` Bernstein exponent is at least `(u+5) ln 2` at the `2^29`
sample threshold. -/
theorem UM_exponent_core {L n u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ)) :
    ((u : ℝ) + 6) * Real.log 2 ≤
      (n : ℝ) * tauUM L n u ^ 2 / (2 * (171 / (3600 * (L : ℝ))) + 2 * 1 * tauUM L n u / 3) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hn0 : (0 : ℝ) < n := by
    have h1 : (0 : ℝ) < (2 : ℝ) ^ 29 * (L : ℝ) := by positivity
    have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
    have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    have h2 : (0 : ℝ) < (u : ℝ) + Real.log (L : ℝ) := by linarith
    nlinarith [mul_pos h1 h2]
  have hu3 : (3 : ℝ) ≤ u := by exact_mod_cast hu
  have hfrac : 256 * ((u : ℝ) + 3) * (L : ℝ) / (n : ℝ) ≤ (1 / 1000) ^ 2 := by
    rw [div_le_iff₀ hn0]
    have hlog : 0 ≤ Real.log (L : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    have hu5 : ((u : ℝ) + 3) ≤ 2 * u := by linarith
    have hu2 : (2 : ℝ) * u ≤ 2 * ((u : ℝ) + Real.log (L : ℝ)) := by linarith
    have hcoef : 256 * 2 ≤ (1 / 1000) ^ 2 * (2 : ℝ) ^ 29 := by norm_num
    have hLpos : (0 : ℝ) ≤ L := le_of_lt hL0
    nlinarith [mul_nonneg hLpos (by linarith : (0 : ℝ) ≤ u), hnth]
  have hLtau : (L : ℝ) * tauUM L n u ≤ 1 / 1000 := by
    have hsq : ((L : ℝ) * tauUM L n u) ^ 2 ≤ (1 / 1000) ^ 2 := by
      rw [mul_pow, tauUM_sq]
      have hLn : (L : ℝ) * (n : ℝ) ≠ 0 := by positivity
      calc (L : ℝ) ^ 2 * (256 * ((u + 3 : ℕ) : ℝ) / ((n : ℝ) * (L : ℝ)))
          = 256 * ((u : ℝ) + 3) * (L : ℝ) / (n : ℝ) := by
            push_cast
            field_simp
        _ ≤ (1 / 1000) ^ 2 := hfrac
    have hτ : 0 ≤ tauUM L n u := by unfold tauUM; positivity
    have hnn : 0 ≤ (L : ℝ) * tauUM L n u := mul_nonneg (le_of_lt hL0) hτ
    nlinarith [hsq, hnn]
  have hratio : (n : ℝ) * tauUM L n u ^ 2 /
        (2 * (171 / (3600 * (L : ℝ))) + 2 * 1 * tauUM L n u / 3) =
      256 * ((u : ℝ) + 3) / (342 / 3600 + (2 / 3) * ((L : ℝ) * tauUM L n u)) := by
    rw [tauUM_sq]
    have hn' : (n : ℝ) ≠ 0 := ne_of_gt hn0
    have hL' : (L : ℝ) ≠ 0 := ne_of_gt hL0
    push_cast
    field_simp
    have hτ : 0 ≤ tauUM L n u := by unfold tauUM; positivity
    have hA : (0 : ℝ) < 3 * 171 + (L : ℝ) * 3600 * tauUM L n u := by
      nlinarith [mul_nonneg (le_of_lt hL0) hτ]
    have hBpos : (0 : ℝ) < 3 * 342 + (L : ℝ) * 2 * 3600 * tauUM L n u := by
      nlinarith [mul_nonneg (le_of_lt hL0) hτ]
    field_simp
    ring
  rw [hratio]
  have hden : 342 / 3600 + (2 / 3) * ((L : ℝ) * tauUM L n u) ≤
      342 / 3600 + (2 / 3) * (1 / 1000) := by linarith
  have hmain : ((u : ℝ) + 6) * Real.log 2 ≤
      256 * ((u : ℝ) + 3) / (342 / 3600 + (2 / 3) * (1 / 1000)) := by
    have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    have h1 : ((u : ℝ) + 6) * Real.log 2 ≤ ((u : ℝ) + 6) * (7 / 10) :=
      mul_le_mul_of_nonneg_left hlog2 (by linarith [Nat.cast_nonneg (α := ℝ) u])
    have h2 : ((u : ℝ) + 6) ≤ ((u : ℝ) + 3) * (8 / 3) := by linarith
    have h3 : (8 / 3 : ℝ) * (7 / 10) ≤ 256 / (342 / 3600 + (2 / 3) * (1 / 1000)) := by
      norm_num
    have h4 : ((u : ℝ) + 6) * (7 / 10) ≤ (((u : ℝ) + 3) * (8 / 3)) * (7 / 10) :=
      mul_le_mul_of_nonneg_right h2 (by norm_num)
    have h5 : (((u : ℝ) + 3) * (8 / 3)) * (7 / 10) ≤
        (256 / (342 / 3600 + (2 / 3) * (1 / 1000))) * ((u : ℝ) + 3) := by
      rw [show (((u : ℝ) + 3) * (8 / 3)) * (7 / 10) =
        ((8 / 3) * (7 / 10)) * ((u : ℝ) + 3) by ring]
      exact mul_le_mul_of_nonneg_right h3 (by linarith [Nat.cast_nonneg (α := ℝ) u])
    have h6 : (256 / (342 / 3600 + (2 / 3) * (1 / 1000))) * ((u : ℝ) + 3) =
        256 * ((u : ℝ) + 3) / (342 / 3600 + (2 / 3) * (1 / 1000)) := by ring
    linarith
  refine hmain.trans ?_
  have hnum : (0 : ℝ) ≤ 256 * ((u : ℝ) + 3) := by
    linarith [Nat.cast_nonneg (α := ℝ) u]
  have hB : (0 : ℝ) < 342 / 3600 + (2 / 3) * ((L : ℝ) * tauUM L n u) := by
    have hτ : 0 ≤ tauUM L n u := by unfold tauUM; positivity
    have h1 : 0 ≤ (L : ℝ) * tauUM L n u := mul_nonneg (le_of_lt hL0) hτ
    linarith
  exact div_le_div_of_nonneg_left hnum hB hden

/-- Completeness concentration of the `(UM)` conjunct at `h = L`: at
`n >= 2^29 L (u+ln L)` and `g` with the letter counts of the truth, the
letter-mean test rejects with probability at most `2^{-(u+2)}`. -/
theorem UMconj_tail {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L) (hL : 2 ≤ L)
    (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (hg : ∀ a, readCount g a = genomeCount S a) :
    eventProb (noisy5Law S L) n (fun r => ¬ UMconj u g r) ≤ (1 / 2 : ℝ) ^ (u + 2) := by
  classical
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hnpos : (0 : ℝ) < n := by
    have h1 : (0 : ℝ) < (2 : ℝ) ^ 29 * (L : ℝ) := by
      have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      positivity
    have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
    have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    have h2 : (0 : ℝ) < (u : ℝ) + Real.log (L : ℝ) := by linarith
    nlinarith [mul_pos h1 h2]
  have htau_pos : 0 < tauUM L n u := by
    rw [show tauUM L n u = Real.sqrt (256 * ((u + 3 : ℕ) : ℝ) / ((n : ℝ) * (L : ℝ)))
      from rfl]
    apply Real.sqrt_pos.mpr
    apply div_pos _ (by positivity)
    have : (0 : ℝ) < ((u + 3 : ℕ) : ℝ) := by positivity
    positivity
  have hletter : ∀ a : DNA,
      eventProb (noisy5Law S L) n
        (fun r => tauUM L n u < |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|) ≤
        (1 / 2 : ℝ) ^ (u + 5) := by
    intro a
    set m := mLetter S L a with hm
    have hmean_eq : (∑ y : DNARead L,
        noisy5Law S L y * (((readCount y a : ℝ) - m) / (L : ℝ))) = 0 := by
      have h := expect_readCount_eq_mLetter S L a
      rw [← hm] at h
      have e1 : (∑ y : DNARead L, noisy5Law S L y * (((readCount y a : ℝ) - m) / (L : ℝ))) =
          ((∑ y : DNARead L, noisy5Law S L y * ((readCount y a : ℝ) - m))) / (L : ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro y _
        ring
      have e2 : (∑ y : DNARead L, noisy5Law S L y * ((readCount y a : ℝ) - m)) =
          AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S (fun y => (readCount y a : ℝ)) - m := by
        unfold AssemblyP1.Noisy5BLGuardRandom.expect
        rw [show (∑ y : DNARead L, noisy5Law S L y * ((readCount y a : ℝ) - m)) =
            ∑ y : DNARead L,
              (noisy5Law S L y * (readCount y a : ℝ) - noisy5Law S L y * m) by
          apply Finset.sum_congr rfl
          intro y _
          ring]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
      rw [e1, e2, h, sub_self, zero_div]
    have hvar : (∑ y : DNARead L,
        noisy5Law S L y * (((readCount y a : ℝ) - m) / (L : ℝ)) ^ 2) ≤
        171 / (3600 * (L : ℝ)) := by
      have hsq := expect_centered_sq (L := L) S a
      rw [← hm] at hsq
      have hσle : varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) ≤
          171 * (L : ℝ) / 3600 := varNoisy_le_self S hSL a
      have hsum : (∑ y : DNARead L,
          noisy5Law S L y * (((readCount y a : ℝ) - m) / (L : ℝ)) ^ 2) =
          (∑ y : DNARead L, noisy5Law S L y * ((readCount y a : ℝ) - m) ^ 2) / (L : ℝ) ^ 2 := by
        rw [show (∑ y : DNARead L,
            noisy5Law S L y * (((readCount y a : ℝ) - m) / (L : ℝ)) ^ 2) =
            ∑ y : DNARead L,
              noisy5Law S L y * ((readCount y a : ℝ) - m) ^ 2 / (L : ℝ) ^ 2 by
          apply Finset.sum_congr rfl
          intro y _
          rw [div_pow]
          ring]
        rw [← Finset.sum_div]
      rw [hsum]
      have e3 : (∑ y : DNARead L, noisy5Law S L y * ((readCount y a : ℝ) - m) ^ 2) =
          AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
            (fun y : DNARead L => ((readCount y a : ℝ) - m) ^ 2) := rfl
      rw [e3, hsq]
      calc varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) / (L : ℝ) ^ 2
          ≤ (171 * (L : ℝ) / 3600) / (L : ℝ) ^ 2 := by gcongr
        _ = 171 / (3600 * (L : ℝ)) := by
            have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
            field_simp
    have hY : ∀ y : DNARead L, |((readCount y a : ℝ) - m) / (L : ℝ)| ≤ 1 := by
      intro y
      have h1 : 0 ≤ (readCount y a : ℝ) := Nat.cast_nonneg _
      have h2 : (readCount y a : ℝ) ≤ (L : ℝ) := by exact_mod_cast readCount_le y a
      have h3 : 0 ≤ m := by rw [hm]; exact mLetter_nonneg S L a
      have h4 : m ≤ (L : ℝ) := by rw [hm]; exact mLetter_le S L a
      have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      rw [abs_div, abs_of_pos hL0, div_le_one hL0, abs_le]
      constructor <;> linarith
    have hbern := AssemblyP1.Noisy5BLTail.bernstein_two_sided (noisy5Law S L)
      (fun y : DNARead L => ((readCount y a : ℝ) - m) / (L : ℝ)) hp hmean_eq (1 : ℝ)
      (171 / (3600 * (L : ℝ))) (by norm_num) hY hvar n (tauUM L n u) htau_pos
    have hfreq : readFreq g a = genomeFreq S a := by
      unfold readFreq genomeFreq
      rw [hg a, hSL]
    have hmfrac : m / (L : ℝ) = lam5 * readFreq g a + 1 / 60 := by
      rw [hm, hfreq]
      unfold mLetter
      have hL0 : (L : ℝ) ≠ 0 := by
        have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
        linarith
      field_simp
      ring
    have hmono : eventProb (noisy5Law S L) n
        (fun r => tauUM L n u < |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|) ≤
        eventProb (noisy5Law S L) n
          (fun r => (n : ℝ) * tauUM L n u ≤
            |∑ i : Fin n, ((readCount (r i) a : ℝ) - m) / (L : ℝ)|) := by
      apply AssemblyP1.DirectSpectrumRecovery.eventProb_mono _ hp n
      intro r hr
      have h1 : Xbar r a / (L : ℝ) - m / (L : ℝ) =
          (1 / (n : ℝ)) * ∑ i : Fin n, ((readCount (r i) a : ℝ) - m) / (L : ℝ) := by
        unfold Xbar
        rw [show (1 / (n : ℝ)) * ∑ i : Fin n, ((readCount (r i) a : ℝ) - m) / (L : ℝ) =
            (1 / (n : ℝ)) * ((∑ i : Fin n, ((readCount (r i) a : ℝ) - m)) / (L : ℝ)) by
          rw [← Finset.sum_div]]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
      have h2 : tauUM L n u <
          |(1 / (n : ℝ)) * ∑ i : Fin n, ((readCount (r i) a : ℝ) - m) / (L : ℝ)| := by
        simpa only [← h1, ← hmfrac] using hr
      have hn1 : (0 : ℝ) < n := hnpos
      have h3 : (n : ℝ) * tauUM L n u <
          |∑ i : Fin n, ((readCount (r i) a : ℝ) - m) / (L : ℝ)| := by
        have h := mul_lt_mul_of_pos_left h2 hn1
        have e : (n : ℝ) *
            |(1 / (n : ℝ)) * ∑ i : Fin n, ((readCount (r i) a : ℝ) - m) / (L : ℝ)| =
            |∑ i : Fin n, ((readCount (r i) a : ℝ) - m) / (L : ℝ)| := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (n : ℝ) by positivity)]
          field_simp
        rwa [e] at h
      exact le_of_lt h3
    refine hmono.trans (hbern.trans ?_)
    have hcore := UM_exponent_core hL hu hnth
    have h2eq : 2 * Real.exp (-(((u : ℝ) + 6) * Real.log 2)) = (1 / 2 : ℝ) ^ (u + 5) := by
      rw [half_pow_eq_exp]
      rw [show ((u + 5 : ℕ) : ℝ) = (u : ℝ) + 5 by push_cast; ring]
      rw [show -(((u : ℝ) + 6) * Real.log 2) =
        -(((u : ℝ) + 5) * Real.log 2) - Real.log 2 by ring]
      rw [Real.exp_sub, Real.exp_neg, Real.exp_log (by norm_num)]
      ring
    calc 2 * Real.exp (-↑n * tauUM L n u ^ 2 /
          (2 * (171 / (3600 * (L : ℝ))) + 2 * 1 * tauUM L n u / 3))
        ≤ 2 * Real.exp (-(((u : ℝ) + 6) * Real.log 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          rw [show -↑n * tauUM L n u ^ 2 /
              (2 * (171 / (3600 * (L : ℝ))) + 2 * 1 * tauUM L n u / 3) =
              -(↑n * tauUM L n u ^ 2 /
                (2 * (171 / (3600 * (L : ℝ))) + 2 * 1 * tauUM L n u / 3)) by ring]
          rw [neg_le_neg_iff]
          exact hcore
      _ = (1 / 2 : ℝ) ^ (u + 5) := h2eq

  have hunion : eventProb (noisy5Law S L) n (fun r => ¬ UMconj u g r) ≤
      ∑ a : DNA, eventProb (noisy5Law S L) n
        (fun r => tauUM L n u < |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|) := by
    unfold eventProb
    calc (∑ r : Fin n → DNARead L,
          (if ¬ UMconj u g r then tupleLikelihood (noisy5Law S L) n r else 0))
        ≤ ∑ r : Fin n → DNARead L, ∑ a : DNA,
            (if tauUM L n u < |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|
              then tupleLikelihood (noisy5Law S L) n r else 0) := by
          apply Finset.sum_le_sum
          intro r _
          by_cases h : ¬ UMconj u g r
          · rw [ite_eq_left h]
            have hex : ∃ a : DNA,
                tauUM L n u < |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)| := by
              unfold UMconj at h
              push Not at h
              exact h
            obtain ⟨a0, ha0⟩ := hex
            have hle : (1 : ℝ) ≤ ∑ a : DNA,
                (if tauUM L n u < |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|
                  then (1 : ℝ) else 0) := by
              have h1 : (if tauUM L n u <
                  |Xbar r a0 / (L : ℝ) - (lam5 * readFreq g a0 + 1 / 60)| then (1 : ℝ) else 0) = 1 := by
                rw [ite_eq_left ha0]
              have h2 := Finset.single_le_sum
                (f := fun a : DNA =>
                  (if tauUM L n u < |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|
                    then (1 : ℝ) else 0))
                (fun a _ => by positivity) (Finset.mem_univ a0)
              rwa [h1] at h2
            have hterm : ∀ a : DNA,
                (if tauUM L n u < |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|
                  then tupleLikelihood (noisy5Law S L) n r else 0) =
                tupleLikelihood (noisy5Law S L) n r *
                  (if tauUM L n u < |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|
                    then (1 : ℝ) else 0) := by
              intro a
              by_cases ha : tauUM L n u <
                  |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|
              · rw [ite_eq_left ha, ite_eq_left ha, mul_one]
              · rw [ite_eq_right ha, ite_eq_right ha, mul_zero]
            simp_rw [hterm, ← Finset.mul_sum]
            have hnk := tupleLikelihood_nonneg (noisy5Law S L) n r hp.1
            nlinarith
          · rw [ite_eq_right h]
            apply Finset.sum_nonneg
            intro a _
            by_cases ha : tauUM L n u <
                |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|
            · rw [ite_eq_left ha]
              exact tupleLikelihood_nonneg (noisy5Law S L) n r hp.1
            · rw [ite_eq_right ha]
      _ = ∑ a : DNA, ∑ r : Fin n → DNARead L,
            (if tauUM L n u < |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|
              then tupleLikelihood (noisy5Law S L) n r else 0) := Finset.sum_comm
  refine hunion.trans ?_
  calc (∑ a : DNA, eventProb (noisy5Law S L) n
        (fun r => tauUM L n u < |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|))
      ≤ ∑ _a : DNA, (1 / 2 : ℝ) ^ (u + 5) := Finset.sum_le_sum (fun a _ => hletter a)
    _ = 4 * (1 / 2 : ℝ) ^ (u + 5) := sum_DNA_const _
    _ ≤ (1 / 2 : ℝ) ^ (u + 2) := by
        rw [show u + 5 = (u + 2) + 3 by omega, pow_add]
        have h3 : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
        rw [h3]
        have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (u + 2) := by positivity
        nlinarith

end

end AssemblyP1.Noisy5BLGuardConc
