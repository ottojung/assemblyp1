import AssemblyP1.Noisy5BLStatistic
import AssemblyP1.X10K14Channel

set_option autoImplicit false

/-!
# Sample bound pieces for the order-15 inversion at `eps = 1/20` (#506 milestone 3)

This module formalizes the analytical pieces of the `r = 15` sample bound of
`docs/research/x10-k14-506.md` Lemma 4.1 and Theorem I:

* the constants `V_15 = 225 alpha^30`, `B_15 = alpha^15` and
  `C_15 = 8 V_15 + (8/3) B_15` (the `r = 15` analogue of the merged `bernCB`);
* the uniform per-coordinate bounds `|T_c| <= B_15` and
  `|T_c - D_15(S)_c / L| <= 2 B_15`;
* the variance bound `Var(T_c) <= V_15 / L`, both for one clean read and for
  the noisy law, by the same covariance argument as the audited `r <= 9`
  result but with the explicit `r = 15` constants;
* the per-coordinate Bernstein tail at deviation `1/(2L)`, the union bound
  over the `4^15` coordinates, and the rounding gate.

Everything here is exactly `eps = 1/20`; no other noise rate is considered.
-/

namespace AssemblyP1.X10K14Sample

open Finset
open SourceFaithfulIs ResearchQuestions ResearchPopulation NoisyReadModel
open Noisy5ChannelAlgebra Noisy5BLUpperConcentration Noisy5BLStatistic Noisy5AdjacentLower
open Noisy5BLTail OrientedRigidity X10K14Inversion X10K14Channel FiniteReadRecovery
open scoped BigOperators Classical

noncomputable section

variable {L : ℕ}

/-! ## Constants for `r = 15` -/

/-- The `r = 15` variance constant `V_15 = 15^2 alpha^30 = 225 alpha^30`. -/
noncomputable def V15 : ℝ := 225 * alpha5 ^ 30

/-- The `r = 15` per-coordinate amplitude `B_15 = alpha^15`. -/
noncomputable def B15 : ℝ := alpha5 ^ 15

/-- The `r = 15` Bernstein denominator constant
`C_15 = 8 V_15 + (8/3) alpha^15` (with `M = 2 B_15` and deviation `1/(2L)`). -/
noncomputable def C15 : ℝ := 8 * V15 + (8 / 3) * B15

theorem B15_pos : 0 < B15 := by
  unfold B15
  exact pow_pos alpha5_pos 15

theorem V15_pos : 0 < V15 := by
  unfold V15
  exact mul_pos (by norm_num) (pow_pos alpha5_pos 30)

theorem C15_pos : 0 < C15 := by
  unfold C15
  have := B15_pos
  have := V15_pos
  positivity

theorem one_le_B15 : (1 : ℝ) ≤ B15 := by
  have h : (1 : ℝ) ≤ alpha5 ^ 15 := one_le_pow₀ alpha5_ge_one
  simpa [B15] using h

/-- `C_15` is the `r = 15` analogue of `bernCB`: from `M = 2 B_15` and
`eps = 1/(2L)`, `4 (2 V_15 + 2 M eps / 3) = C_15`. -/
theorem C15_eq : C15 = 8 * V15 + (8 / 3) * B15 := rfl

/-! ## Per-coordinate amplitude bounds -/

/-- `|T_{t,c}| <= B_15` for a `15`-mer query. -/
theorem abs_Tstat15_le {L : ℕ} (c : Fin 15 → DNA) (t : Fin 15 → Fin L)
    (Y : DNARead L) (hL : 0 < L) : |Tstat c t Y| ≤ B15 := by
  have h := abs_Tstat_le_alpha c t Y hL
  simpa [B15] using h

/-- `|T_{t,c} - D_{t,c}(S)/L| <= 2 B_15` for a `15`-mer query. -/
theorem abs_centered_Tstat15_le {L : ℕ} (c : Fin 15 → DNA) (t : Fin 15 → Fin L)
    (S : DNAGenome) (Y : DNARead L) (hL : 0 < L) :
    |Tstat c t Y - (Dcount S c t : ℝ) / (L : ℝ)| ≤ 2 * B15 := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hD : (Dcount S c t : ℝ) ≤ (L : ℝ) := by exact_mod_cast Dcount_le S c t
  have hD0 : (0 : ℝ) ≤ (Dcount S c t : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (Dcount S c t : ℝ) / (L : ℝ) := div_nonneg hD0 hLr.le
  have hm1 : (Dcount S c t : ℝ) / (L : ℝ) ≤ 1 := by
    rw [div_le_one hLr]
    exact hD
  have htri : |Tstat c t Y - (Dcount S c t : ℝ) / (L : ℝ)|
      ≤ |Tstat c t Y| + |(Dcount S c t : ℝ) / (L : ℝ)| := by
    have := abs_add_le (Tstat c t Y) (-((Dcount S c t : ℝ) / (L : ℝ)))
    simpa [sub_eq_add_neg, abs_neg] using this
  calc |Tstat c t Y - (Dcount S c t : ℝ) / (L : ℝ)|
      ≤ |Tstat c t Y| + |(Dcount S c t : ℝ) / (L : ℝ)| := htri
    _ ≤ B15 + 1 := by
        apply add_le_add (abs_Tstat15_le c t Y hL)
        rw [abs_of_nonneg hm0]
        exact hm1
    _ ≤ B15 + B15 := by linarith [one_le_B15]
    _ = 2 * B15 := by ring

/-! ## The `r = 15` variance bound

The covariance argument is the audited one (`var_Tstat_channel_le`); only the
final numerical step is kept symbolic (`hV`), so the same proof serves
`r = 15` with `V_15 = 225 alpha^30`. -/

theorem var_Tstat_channel_le_of_mul_bound {r : ℕ} (c : Fin r → DNA)
    (t : Fin r → Fin L) (ht : Function.Injective t) (u : DNARead L) (hL : 2 ≤ L)
    {V : ℝ} (hV : (r : ℝ) ^ 2 * alpha5 ^ (2 * r) ≤ V) :
    (∑ Y : DNARead L, readChannel (1 / 20) u Y *
        (Tstat c t Y - mT c t (readChannel (1 / 20) u)) ^ 2)
      ≤ V / (L : ℝ) := by
  classical
  have : NeZero L := ⟨by omega⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set p : DNARead L → ℝ := readChannel (1 / 20) u with hpdef
  have hp : IsPmf p := readChannel_isPmf u
  set D : Finset (Fin L) :=
    Finset.univ.image (fun ij : Fin r × Fin r => t ij.1 - t ij.2) with hD
  have hDcard : D.card ≤ r ^ 2 := by
    calc D.card ≤ (Finset.univ : Finset (Fin r × Fin r)).card := Finset.card_image_le
      _ = r ^ 2 := by
          rw [Finset.card_univ, Fintype.card_prod]
          simp
          ring
  have hDcast : (D.card : ℝ) ≤ (r : ℝ) ^ 2 := by
    exact_mod_cast hDcard
  have hx : ∀ x : Fin L,
      (∑ x' : Fin L, |covZ c t p x x'|) ≤ (D.card : ℝ) * alpha5 ^ (2 * r) := by
    intro x
    have hsub : (Finset.univ.filter (fun x' : Fin L => covZ c t p x x' ≠ 0))
        ⊆ D.image (fun d => x + d) := by
      intro x' hx'
      have hne : covZ c t p x x' ≠ 0 := (Finset.mem_filter.mp hx').2
      by_contra hnot
      apply hne
      apply covZ_eq_zero_of_sep c t ht u x x'
      intro i j hij
      apply hnot
      have h1 : x' = (x + t i) - t j := (eq_sub_iff_add_eq).mpr hij.symm
      have h2 : x' = x + (t i - t j) := by simpa [add_sub_assoc] using h1
      exact Finset.mem_image.mpr ⟨t i - t j, by
        rw [hD]
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩, h2.symm⟩
    calc (∑ x' : Fin L, |covZ c t p x x'|)
        = ∑ x' ∈ Finset.univ.filter (fun x' : Fin L => covZ c t p x x' ≠ 0),
            |covZ c t p x x'| := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x' _
          by_cases h : covZ c t p x x' = 0 <;> simp [h]
      _ ≤ ∑ x' ∈ D.image (fun d => x + d), |covZ c t p x x'| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun x' _ _ => abs_nonneg _)
      _ ≤ ∑ _x' ∈ D.image (fun d => x + d), alpha5 ^ (2 * r) :=
          Finset.sum_le_sum (fun x' _ => covZ_abs_le c t p hp x x')
      _ = (D.card : ℝ) * alpha5 ^ (2 * r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Finset.card_image_of_injective]
          intro d1 d2 hd
          exact add_left_cancel hd
  have hmain : (∑ x : Fin L, ∑ x' : Fin L, covZ c t p x x')
      ≤ (L : ℝ) * (r : ℝ) ^ 2 * alpha5 ^ (2 * r) := by
    calc (∑ x : Fin L, ∑ x' : Fin L, covZ c t p x x')
        ≤ ∑ x : Fin L, ∑ x' : Fin L, |covZ c t p x x'| := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro x' _
          exact le_abs_self _
      _ ≤ ∑ _x : Fin L, (D.card : ℝ) * alpha5 ^ (2 * r) :=
          Finset.sum_le_sum (fun x _ => hx x)
      _ = (L : ℝ) * (D.card : ℝ) * alpha5 ^ (2 * r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (L : ℝ) * (r : ℝ) ^ 2 * alpha5 ^ (2 * r) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hDcast hLpos.le
          · exact pow_nonneg alpha5_pos.le _
  rw [var_Tstat_eq c t p hp]
  calc (1 / (L : ℝ) ^ 2) * ∑ x : Fin L, ∑ x' : Fin L, covZ c t p x x'
      ≤ (1 / (L : ℝ) ^ 2) * ((L : ℝ) * (r : ℝ) ^ 2 * alpha5 ^ (2 * r)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (r : ℝ) ^ 2 * alpha5 ^ (2 * r) / (L : ℝ) := by
        have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
        have hLinv : (L : ℝ) * ((L : ℝ)⁻¹) ^ 2 = (L : ℝ)⁻¹ := by
          rw [sq, ← mul_assoc, mul_inv_cancel₀ hLne, one_mul]
        calc (1 / (L : ℝ) ^ 2) * ((L : ℝ) * (r : ℝ) ^ 2 * alpha5 ^ (2 * r))
            = ((L : ℝ)⁻¹) ^ 2 * ((L : ℝ) * (r : ℝ) ^ 2 * alpha5 ^ (2 * r)) := by
              rw [one_div, inv_pow]
          _ = ((L : ℝ) * ((L : ℝ)⁻¹) ^ 2) * ((r : ℝ) ^ 2 * alpha5 ^ (2 * r)) := by
              ring
          _ = (L : ℝ)⁻¹ * ((r : ℝ) ^ 2 * alpha5 ^ (2 * r)) := by rw [hLinv]
          _ = (r : ℝ) ^ 2 * alpha5 ^ (2 * r) / (L : ℝ) := by
              rw [div_eq_mul_inv]
              ring
    _ ≤ V / (L : ℝ) := div_le_div_of_nonneg_right hV hLpos.le

/-- The `r = 15` variance bound for one clean read: `Var(T) <= V_15 / L`. -/
theorem var_Tstat_channel_le_r15 (c : Fin 15 → DNA) (t : Fin 15 → Fin L)
    (ht : Function.Injective t) (u : DNARead L) (hL : 2 ≤ L) :
    (∑ Y : DNARead L, readChannel (1 / 20) u Y *
        (Tstat c t Y - mT c t (readChannel (1 / 20) u)) ^ 2)
      ≤ V15 / (L : ℝ) := by
  apply var_Tstat_channel_le_of_mul_bound c t ht u hL
  unfold V15
  norm_num

/-- The `r = 15` variance bound under the noisy law `noisy5Law`: the average
over the uniform start of the per-start bound. -/
theorem var_Tstat_noisy_le_r15 (S : DNAGenome) (c : Fin 15 → DNA)
    (t : Fin 15 → Fin S.len) (ht : Function.Injective t) (hL : 2 ≤ S.len) :
    (∑ Y : DNARead S.len, noisy5Law S S.len Y *
        (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)) ^ 2)
      ≤ V15 / (S.len : ℝ) := by
  classical
  have hh : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
  have hstep : (∑ Y : DNARead S.len, noisy5Law S S.len Y *
        (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)) ^ 2)
      = (1 / (S.len : ℝ)) * ∑ ρ : Fin S.len, ∑ Y : DNARead S.len,
          readChannel (1 / 20) (S.window S.len ρ) Y *
            (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)) ^ 2 := by
    simp_rw [noisy5Law_eq_avg_self S, mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  rw [hstep]
  have hper : ∀ ρ : Fin S.len,
      (∑ Y : DNARead S.len, readChannel (1 / 20) (S.window S.len ρ) Y *
        (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)) ^ 2)
        ≤ V15 / (S.len : ℝ) := by
    intro ρ
    have hv := var_Tstat_channel_le_r15 c t ht (S.window S.len ρ) hL
    have hm : mT c t (readChannel (1 / 20) (S.window S.len ρ)) =
        (Dcount S c t : ℝ) / (S.len : ℝ) := expect_T_clean_eq_Dcount S c t ht ρ
    rwa [hm] at hv
  calc (1 / (S.len : ℝ)) * ∑ ρ : Fin S.len, ∑ Y : DNARead S.len,
          readChannel (1 / 20) (S.window S.len ρ) Y *
            (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)) ^ 2
      ≤ (1 / (S.len : ℝ)) * ∑ _ρ : Fin S.len, V15 / (S.len : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun ρ _ => hper ρ)
    _ = V15 / (S.len : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-! ## Per-coordinate Bernstein tail at `r = 15` -/

/-- **Per-coordinate Bernstein tail** for a `15`-mer query at deviation
`1/(2L)`: `Pr[(n)/(2L) <= |sum_i (T_i - D/L)|] <= 2 exp(-n/(C_15 L))`. -/
theorem per_query_tail15 (S : DNAGenome) (c : Fin 15 → DNA)
    (t : Fin 15 → Fin S.len) (ht : Function.Injective t) (hL : 2 ≤ S.len)
    (n : ℕ) :
    eventProb (noisy5Law S S.len) n
      (fun R : Fin n → DNARead S.len =>
        (n : ℝ) / (2 * (S.len : ℝ)) ≤
          |∑ i, (Tstat c t (R i) - (Dcount S c t : ℝ) / (S.len : ℝ))|)
      ≤ 2 * Real.exp (-((n : ℝ) / (C15 * (S.len : ℝ)))) := by
  classical
  have hLpos : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
  have hmean : (∑ Y : DNARead S.len, noisy5Law S S.len Y *
        (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ))) = 0 := by
    have h1 := expect_T_noisy_self S c t ht
    have hp1 := (noisy5Law_isPmf S S.len).2
    calc (∑ Y : DNARead S.len, noisy5Law S S.len Y *
          (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)))
        = ∑ Y : DNARead S.len, (noisy5Law S S.len Y * Tstat c t Y
            - (Dcount S c t : ℝ) / (S.len : ℝ) * noisy5Law S S.len Y) := by
          apply Finset.sum_congr rfl
          intro Y _
          ring
      _ = (∑ Y : DNARead S.len, noisy5Law S S.len Y * Tstat c t Y)
            - (Dcount S c t : ℝ) / (S.len : ℝ) *
              (∑ Y : DNARead S.len, noisy5Law S S.len Y) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 0 := by rw [h1, hp1]; ring
  have hbound : ∀ Y : DNARead S.len,
      |Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)| ≤ 2 * B15 :=
    fun Y => abs_centered_Tstat15_le c t S Y S.len_pos
  have hvar := var_Tstat_noisy_le_r15 S c t ht hL
  have hM : (0 : ℝ) < 2 * B15 := by
    have := B15_pos; linarith
  have hε : (0 : ℝ) < 1 / (2 * (S.len : ℝ)) := by positivity
  have h2 := bernstein_two_sided (noisy5Law S S.len)
    (fun Y => Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ))
    (noisy5Law_isPmf S S.len) hmean (2 * B15) (V15 / (S.len : ℝ)) hM hbound hvar
    n (1 / (2 * (S.len : ℝ))) hε
  have eS : (n : ℝ) * (1 / (2 * (S.len : ℝ))) = (n : ℝ) / (2 * (S.len : ℝ)) := by
    ring
  rw [eS] at h2
  have e : (-(n : ℝ) * (1 / (2 * (S.len : ℝ))) ^ 2
      / (2 * (V15 / (S.len : ℝ)) + 2 * (2 * B15) * (1 / (2 * (S.len : ℝ))) / 3))
      = (-((n : ℝ) / (C15 * (S.len : ℝ)))) := by
    have hCB : C15 = 8 * V15 + (8 / 3) * B15 := C15_eq
    have hLne : (S.len : ℝ) ≠ 0 := ne_of_gt hLpos
    have h2L : (2 : ℝ) * (S.len : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hCBL : C15 * (S.len : ℝ) ≠ 0 := ne_of_gt (mul_pos C15_pos hLpos)
    have hVL : (0 : ℝ) < V15 / (S.len : ℝ) := div_pos V15_pos hLpos
    have hDpos : (0 : ℝ) < 2 * (V15 / (S.len : ℝ))
        + 2 * (2 * B15) * (1 / (2 * (S.len : ℝ))) / 3 := by
      have t2 : (0 : ℝ) ≤ 2 * (2 * B15) * (1 / (2 * (S.len : ℝ))) / 3 := by
        apply div_nonneg _ (by norm_num)
        apply mul_nonneg _ (div_nonneg (by norm_num) (by linarith))
        linarith [B15_pos]
      linarith [hVL]
    have hDne : 2 * (V15 / (S.len : ℝ))
        + 2 * (2 * B15) * (1 / (2 * (S.len : ℝ))) / 3 ≠ 0 := ne_of_gt hDpos
    rw [hCB]
    field_simp
    ring
  rw [e] at h2
  exact h2

/-! ## Union bound over the `4^15` coordinates -/

/-- There are `4^15` DNA `15`-mers. -/
theorem card_mer15 : Fintype.card (Fin 15 → DNA) = 4 ^ 15 := by
  rw [Fintype.card_fun]
  simp [DNA]

/-- The bad event over all `4^15` coordinates: some coordinate deviates by
`1/(2L)` or more. -/
theorem bad15_le (S : DNAGenome) (hL : 2 ≤ S.len) (h15 : 15 ≤ S.len) (n : ℕ) :
    eventProb (noisy5Law S S.len) n
      (fun R => ∃ c : Fin 15 → DNA,
        (n : ℝ) / (2 * (S.len : ℝ)) ≤
          |∑ i, (Tstat c (consecutive h15) (R i) -
            (Dcount S c (consecutive h15) : ℝ) / (S.len : ℝ))|)
      ≤ (4 ^ 15 : ℝ) * (2 * Real.exp (-((n : ℝ) / (C15 * (S.len : ℝ))))) := by
  refine (DirectSpectrumRecovery.eventProb_exists_le (noisy5Law S S.len)
    (noisy5Law_isPmf S S.len) n (fun c R =>
      (n : ℝ) / (2 * (S.len : ℝ)) ≤
        |∑ i, (Tstat c (consecutive h15) (R i) -
          (Dcount S c (consecutive h15) : ℝ) / (S.len : ℝ))|)).trans ?_
  have hsum : (∑ _c : Fin 15 → DNA,
      2 * Real.exp (-((n : ℝ) / (C15 * (S.len : ℝ)))))
      = (4 ^ 15 : ℝ) * (2 * Real.exp (-((n : ℝ) / (C15 * (S.len : ℝ))))) := by
    rw [Finset.sum_const, Finset.card_univ, card_mer15, nsmul_eq_mul]
    norm_num
  rw [← hsum]
  apply Finset.sum_le_sum
  intro c _
  exact per_query_tail15 S c (consecutive h15) (consecutive_injective h15) hL n

/-! ## The rounding gate -/

/-- The inverse-channel estimate of `D_15(S)_c` from `n` reads, rounded. -/
noncomputable def est15 (S : DNAGenome) (h15 : 15 ≤ S.len) (n : ℕ)
    (c : Fin 15 → DNA) (R : Fin n → DNARead S.len) : ℤ :=
  round ((S.len : ℝ) * ((1 / (n : ℝ)) *
    ∑ i, Tstat c (consecutive h15) (R i)))

/-- The per-coordinate good event: the average inverse statistic is within
`1/(2L)` of `D_15(S)_c / L`. -/
def Good15 (S : DNAGenome) (h15 : 15 ≤ S.len) (n : ℕ) (c : Fin 15 → DNA)
    (R : Fin n → DNARead S.len) : Prop :=
  |∑ i, (Tstat c (consecutive h15) (R i) -
    (Dcount S c (consecutive h15) : ℝ) / (S.len : ℝ))|
    < (n : ℝ) / (2 * (S.len : ℝ))

/-- On the good event the rounded estimate is exact. -/
theorem est15_eq_of_good (S : DNAGenome) (hL : 2 ≤ S.len) (h15 : 15 ≤ S.len)
    {n : ℕ} (hn : 0 < n) (c : Fin 15 → DNA) (R : Fin n → DNARead S.len)
    (h : Good15 S h15 n c R) :
    est15 S h15 n c R = (Dcount S c (consecutive h15) : ℤ) := by
  have hLpos : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply round_eq_of_abs_lt_half
  push_cast
  have halg : (S.len : ℝ) * ((1 / (n : ℝ)) *
        ∑ i, Tstat c (consecutive h15) (R i))
      - (Dcount S c (consecutive h15) : ℝ)
      = ((S.len : ℝ) / (n : ℝ)) *
        ∑ i, (Tstat c (consecutive h15) (R i) -
          (Dcount S c (consecutive h15) : ℝ) / (S.len : ℝ)) := by
    have hsum : (∑ i : Fin n, (Tstat c (consecutive h15) (R i) -
          (Dcount S c (consecutive h15) : ℝ) / (S.len : ℝ)))
        = (∑ i : Fin n, Tstat c (consecutive h15) (R i))
          - (n : ℝ) * ((Dcount S c (consecutive h15) : ℝ) / (S.len : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    field_simp
    try ring
  rw [halg, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.len : ℝ) / (n : ℝ))]
  calc ((S.len : ℝ) / (n : ℝ)) *
        |∑ i, (Tstat c (consecutive h15) (R i) -
          (Dcount S c (consecutive h15) : ℝ) / (S.len : ℝ))|
      < ((S.len : ℝ) / (n : ℝ)) * ((n : ℝ) / (2 * (S.len : ℝ))) :=
        mul_lt_mul_of_pos_left h (by positivity)
    _ = 1 / 2 := by field_simp

/-- **The gate.** If the union-bound budget is at most `δ`, then with
probability at least `1 - δ` every one of the `4^15` rounded inverse-channel
estimates equals the true `15`-mer count of `S`. -/
theorem gate15 (S : DNAGenome) (hL : 2 ≤ S.len) (h15 : 15 ≤ S.len)
    {δ : ℝ} (_hδ0 : 0 < δ) {n : ℕ} (hn : 0 < n)
    (hgate : (4 ^ 15 : ℝ) *
      (2 * Real.exp (-((n : ℝ) / (C15 * (S.len : ℝ))))) ≤ δ) :
    1 - δ ≤ eventProb (noisy5Law S S.len) n
      (fun R => ∀ c : Fin 15 → DNA,
        est15 S h15 n c R = (Dcount S c (consecutive h15) : ℤ)) := by
  have hbad := bad15_le S hL h15 n
  have hcompl := eventProb_compl (noisy5Law S S.len) (noisy5Law_isPmf S S.len) n
    (fun R => ∃ c : Fin 15 → DNA,
      (n : ℝ) / (2 * (S.len : ℝ)) ≤
        |∑ i, (Tstat c (consecutive h15) (R i) -
          (Dcount S c (consecutive h15) : ℝ) / (S.len : ℝ))|)
  have hcongr : eventProb (noisy5Law S S.len) n
        (fun R => ¬ ∃ c : Fin 15 → DNA,
          (n : ℝ) / (2 * (S.len : ℝ)) ≤
            |∑ i, (Tstat c (consecutive h15) (R i) -
              (Dcount S c (consecutive h15) : ℝ) / (S.len : ℝ))|)
      = eventProb (noisy5Law S S.len) n
        (fun R => ∀ c : Fin 15 → DNA, Good15 S h15 n c R) := by
    apply eventProb_congr
    intro R
    constructor
    · intro h c
      by_contra hc
      exact h ⟨c, not_lt.mp hc⟩
    · rintro h ⟨c, hc⟩
      have hlt : |∑ i, (Tstat c (consecutive h15) (R i) -
          (Dcount S c (consecutive h15) : ℝ) / (S.len : ℝ))|
          < (n : ℝ) / (2 * (S.len : ℝ)) := h c
      linarith
  have hlow : 1 - δ ≤ eventProb (noisy5Law S S.len) n
        (fun R => ¬ ∃ c : Fin 15 → DNA,
          (n : ℝ) / (2 * (S.len : ℝ)) ≤
            |∑ i, (Tstat c (consecutive h15) (R i) -
              (Dcount S c (consecutive h15) : ℝ) / (S.len : ℝ))|) := by
    linarith
  calc 1 - δ ≤ eventProb (noisy5Law S S.len) n
        (fun R => ¬ ∃ c : Fin 15 → DNA,
          (n : ℝ) / (2 * (S.len : ℝ)) ≤
            |∑ i, (Tstat c (consecutive h15) (R i) -
              (Dcount S c (consecutive h15) : ℝ) / (S.len : ℝ))|) := hlow
    _ = eventProb (noisy5Law S S.len) n
        (fun R => ∀ c : Fin 15 → DNA, Good15 S h15 n c R) := hcongr
    _ ≤ eventProb (noisy5Law S S.len) n
        (fun R => ∀ c : Fin 15 → DNA,
          est15 S h15 n c R = (Dcount S c (consecutive h15) : ℤ)) := by
        unfold eventProb
        apply Finset.sum_le_sum
        intro R _
        have hnn := tupleLikelihood_nonneg (noisy5Law S S.len) n R
          (noisy5Law_isPmf S S.len).1
        by_cases hE : (∀ c : Fin 15 → DNA, Good15 S h15 n c R)
        · have hF : (∀ c : Fin 15 → DNA,
              est15 S h15 n c R = (Dcount S c (consecutive h15) : ℤ)) :=
            fun c => est15_eq_of_good S hL h15 hn c R (hE c)
          simp [hE, hF]
        · by_cases hF : (∀ c : Fin 15 → DNA,
              est15 S h15 n c R = (Dcount S c (consecutive h15) : ℤ))
          · simp [hE, hF, hnn]
          · simp [hE, hF]

/-! ## Threshold forms

The gate hypothesis `4^15 * 2 exp(-n/(C_15 L)) <= delta` holds once
`n >= C_15 L (log 2 + 15 log 4 + log(1/delta))`, which is in turn implied by
the merged note's `T_inv(u,L) = 9000 L (u+22)` at `u >= 3` whenever
`log(1/delta) <= u log 2`. The numeric comparison with `N*` itself
(`T_inv <= 10^18 N*`) is an imported audited statement of the source note and
is not re-proved here. -/

theorem alpha5_pow30_le : alpha5 ^ 30 ≤ 4.79 := by
  unfold alpha5
  norm_num

theorem alpha5_pow15_le : alpha5 ^ 15 ≤ 2.19 := by
  unfold alpha5
  norm_num

/-- A rational upper bound for the `r = 15` Bernstein constant. -/
theorem C15_le : C15 ≤ 8628 := by
  unfold C15 V15 B15
  have h30 := alpha5_pow30_le
  have h15 := alpha5_pow15_le
  linarith

theorem log_two_le : Real.log 2 ≤ 7 / 10 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

theorem log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

/-- The gate threshold is dominated by the note's `T_inv` term
`9000 L (u+22)` for `u >= 3`. -/
theorem C15_log_threshold_le (u : ℝ) (hu : 3 ≤ u) :
    C15 * (Real.log 2 + 15 * Real.log 4 + u * Real.log 2) ≤ 9000 * (u + 22) := by
  have hlog2 := log_two_le
  have hlog4 : Real.log 4 ≤ 7 / 5 := by
    rw [log_four_eq]
    linarith
  have hlog2pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlog4pos : 0 ≤ Real.log 4 := (Real.log_pos (by norm_num)).le
  have hu0 : 0 ≤ u := by linarith
  have hT : Real.log 2 + 15 * Real.log 4 + u * Real.log 2
      ≤ 7 / 10 + 15 * (7 / 5) + u * (7 / 10) := by
    have h1 : u * Real.log 2 ≤ u * (7 / 10) := mul_le_mul_of_nonneg_left hlog2 hu0
    have h2 : (15 : ℝ) * Real.log 4 ≤ 15 * (7 / 5) :=
      mul_le_mul_of_nonneg_left hlog4 (by norm_num)
    linarith
  have hTpos : 0 ≤ Real.log 2 + 15 * Real.log 4 + u * Real.log 2 := by
    have : 0 ≤ u * Real.log 2 := mul_nonneg hu0 hlog2pos
    linarith
  have hC := C15_le
  calc C15 * (Real.log 2 + 15 * Real.log 4 + u * Real.log 2)
      ≤ 8628 * (7 / 10 + 15 * (7 / 5) + u * (7 / 10)) :=
        mul_le_mul hC hT hTpos (by norm_num)
    _ ≤ 9000 * (u + 22) := by linarith

/-- **The gate from an explicit logarithmic threshold.** -/
theorem gate15_of_threshold (S : DNAGenome) (hL : 2 ≤ S.len) (h15 : 15 ≤ S.len)
    {δ : ℝ} (hδ0 : 0 < δ) {n : ℕ} (hn : 0 < n)
    (hnthr : C15 * (S.len : ℝ) *
      (Real.log 2 + 15 * Real.log 4 + Real.log (1 / δ)) ≤ (n : ℝ)) :
    1 - δ ≤ eventProb (noisy5Law S S.len) n
      (fun R => ∀ c : Fin 15 → DNA,
        est15 S h15 n c R = (Dcount S c (consecutive h15) : ℤ)) := by
  apply gate15 S hL h15 hδ0 hn
  have hLpos : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
  have hApos : (0 : ℝ) < C15 * (S.len : ℝ) := mul_pos C15_pos hLpos
  have hlog : Real.log (2 * (4 : ℝ) ^ 15) + Real.log (1 / δ)
      = Real.log 2 + 15 * Real.log 4 + Real.log (1 / δ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have hnA : Real.log (2 * (4 : ℝ) ^ 15) + Real.log (1 / δ)
      ≤ (n : ℝ) / (C15 * (S.len : ℝ)) := by
    rw [hlog]
    exact (le_div_iff₀ hApos).mpr (by linarith)
  have hexp : Real.exp (-((n : ℝ) / (C15 * (S.len : ℝ))))
      ≤ δ / (2 * (4 : ℝ) ^ 15) := by
    calc Real.exp (-((n : ℝ) / (C15 * (S.len : ℝ))))
        ≤ Real.exp (-(Real.log (2 * (4 : ℝ) ^ 15) + Real.log (1 / δ))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log (δ / (2 * (4 : ℝ) ^ 15))) := by
          congr 1
          rw [one_div, Real.log_inv]
          have h2 : (0 : ℝ) < 2 * (4 : ℝ) ^ 15 := by positivity
          rw [Real.log_div (ne_of_gt hδ0) (ne_of_gt h2)]
          ring
      _ = δ / (2 * (4 : ℝ) ^ 15) := Real.exp_log (by positivity)
  calc (4 ^ 15 : ℝ) * (2 * Real.exp (-((n : ℝ) / (C15 * (S.len : ℝ)))))
      ≤ (4 : ℝ) ^ 15 * (2 * (δ / (2 * (4 : ℝ) ^ 15))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = δ := by
        field_simp

/-- **The gate from the note's `T_inv`**: at `u >= 3`,
`n >= 9000 L (u+22)` and `log(1/delta) <= u log 2` suffice. -/
theorem gate15_of_Tinv (S : DNAGenome) (hL : 2 ≤ S.len) (h15 : 15 ≤ S.len)
    {δ : ℝ} (hδ0 : 0 < δ) {u : ℝ} (hu : 3 ≤ u)
    (hδu : Real.log (1 / δ) ≤ u * Real.log 2)
    {n : ℕ} (hn : 0 < n) (hnT : 9000 * (S.len : ℝ) * (u + 22) ≤ (n : ℝ)) :
    1 - δ ≤ eventProb (noisy5Law S S.len) n
      (fun R => ∀ c : Fin 15 → DNA,
        est15 S h15 n c R = (Dcount S c (consecutive h15) : ℤ)) := by
  apply gate15_of_threshold S hL h15 hδ0 hn
  have hLpos : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
  have hT := C15_log_threshold_le u hu
  have hTL : Real.log 2 + 15 * Real.log 4 + Real.log (1 / δ)
      ≤ Real.log 2 + 15 * Real.log 4 + u * Real.log 2 := by linarith
  calc C15 * (S.len : ℝ) * (Real.log 2 + 15 * Real.log 4 + Real.log (1 / δ))
      ≤ C15 * (S.len : ℝ) * (Real.log 2 + 15 * Real.log 4 + u * Real.log 2) := by
        apply mul_le_mul_of_nonneg_left hTL (mul_nonneg C15_pos.le hLpos.le)
    _ = (S.len : ℝ) * (C15 * (Real.log 2 + 15 * Real.log 4 + u * Real.log 2)) := by
        ring
    _ ≤ (S.len : ℝ) * (9000 * (u + 22)) :=
        mul_le_mul_of_nonneg_left hT hLpos.le
    _ = 9000 * (S.len : ℝ) * (u + 22) := by ring
    _ ≤ (n : ℝ) := hnT

end

end AssemblyP1.X10K14Sample
