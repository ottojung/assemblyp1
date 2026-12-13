import AssemblyP1.Noisy5BLStatistic
import AssemblyP1.X10K14Sample

set_option autoImplicit false

/-!
# Sample bound pieces for the order-16 inversion at `eps = 1/20` (#506 milestone 3)

This module formalizes the analytical pieces of the `r = 16` sample bound of
`docs/research/x10-decoder-half-506.md` Lemma 4.1 and Theorem I16:

* the constants `V_16 = 256 alpha^32`, `B_16 = alpha^16` and
  `C_16 = 8 V_16 + (8/3) B_16`;
* the uniform per-coordinate bounds `|T_c| <= B_16` and
  `|T_c - D_16(S)_c / L| <= 2 B_16`;
* the variance bound `Var(T_c) <= V_16 / L`, both for one clean read and for
  the noisy law, reusing the general-`r` covariance argument of
  `X10K14Sample.var_Tstat_channel_le_of_mul_bound`;
* the per-coordinate Bernstein tail at deviation `1/(2L)`, the union bound
  over the `4^16` coordinates, and the rounding gate;
* the gate at the note's read count `T16(u,L) = max(30000 L(u+24), 3*10^11/L)`
  and the arithmetic comparison with the constant `C_0 = 10^18`.

Everything here is exactly `eps = 1/20`; no other noise rate is considered.
No new axiom, `sorry` or `admit`.
-/

namespace AssemblyP1.X10K16Sample

open Finset
open SourceFaithfulIs ResearchQuestions ResearchPopulation NoisyReadModel
open Noisy5ChannelAlgebra Noisy5BLUpperConcentration Noisy5BLStatistic Noisy5AdjacentLower
open Noisy5BLTail OrientedRigidity X10K14Inversion X10K14Channel FiniteReadRecovery
open scoped BigOperators Classical

noncomputable section

variable {L : ℕ}

/-! ## Constants for `r = 16` -/

/-- The `r = 16` variance constant `V_16 = 16^2 alpha^32 = 256 alpha^32`. -/
noncomputable def V16 : ℝ := 256 * alpha5 ^ 32

/-- The `r = 16` per-coordinate amplitude `B_16 = alpha^16`. -/
noncomputable def B16 : ℝ := alpha5 ^ 16

/-- The `r = 16` Bernstein denominator constant
`C_16 = 8 V_16 + (8/3) alpha^16` (with `M = 2 B_16` and deviation `1/(2L)`). -/
noncomputable def C16 : ℝ := 8 * V16 + (8 / 3) * B16

theorem B16_pos : 0 < B16 := by
  unfold B16
  exact pow_pos alpha5_pos 16

theorem V16_pos : 0 < V16 := by
  unfold V16
  exact mul_pos (by norm_num) (pow_pos alpha5_pos 32)

theorem C16_pos : 0 < C16 := by
  unfold C16
  have := B16_pos
  have := V16_pos
  positivity

theorem one_le_B16 : (1 : ℝ) ≤ B16 := by
  have h : (1 : ℝ) ≤ alpha5 ^ 16 := one_le_pow₀ alpha5_ge_one
  simpa [B16] using h

/-- `C_16` is the `r = 16` analogue of `bernCB`: from `M = 2 B_16` and
`eps = 1/(2L)`, `4 (2 V_16 + 2 M eps / 3) = C_16`. -/
theorem C16_eq : C16 = 8 * V16 + (8 / 3) * B16 := rfl

/-! ## Per-coordinate amplitude bounds -/

/-- `|T_{t,c}| <= B_16` for a `16`-mer query. -/
theorem abs_Tstat16_le {L : ℕ} (c : Fin 16 → DNA) (t : Fin 16 → Fin L)
    (Y : DNARead L) (hL : 0 < L) : |Tstat c t Y| ≤ B16 := by
  have h := abs_Tstat_le_alpha c t Y hL
  simpa [B16] using h

/-- `|T_{t,c} - D_{t,c}(S)/L| <= 2 B_16` for a `16`-mer query. -/
theorem abs_centered_Tstat16_le {L : ℕ} (c : Fin 16 → DNA) (t : Fin 16 → Fin L)
    (S : DNAGenome) (Y : DNARead L) (hL : 0 < L) :
    |Tstat c t Y - (Dcount S c t : ℝ) / (L : ℝ)| ≤ 2 * B16 := by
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
    _ ≤ B16 + 1 := by
        apply add_le_add (abs_Tstat16_le c t Y hL)
        rw [abs_of_nonneg hm0]
        exact hm1
    _ ≤ B16 + B16 := by linarith [one_le_B16]
    _ = 2 * B16 := by ring

/-! ## The `r = 16` variance bound

The covariance argument is the general-`r` one already proved in
`X10K14Sample.var_Tstat_channel_le_of_mul_bound`; only the numerical constant
`V_16 = 256 alpha^32` is new. -/

/-- The `r = 16` variance bound for one clean read: `Var(T) <= V_16 / L`. -/
theorem var_Tstat_channel_le_r16 (c : Fin 16 → DNA) (t : Fin 16 → Fin L)
    (ht : Function.Injective t) (u : DNARead L) (hL : 2 ≤ L) :
    (∑ Y : DNARead L, readChannel (1 / 20) u Y *
        (Tstat c t Y - mT c t (readChannel (1 / 20) u)) ^ 2)
      ≤ V16 / (L : ℝ) := by
  apply X10K14Sample.var_Tstat_channel_le_of_mul_bound c t ht u hL (V := V16)
  unfold V16
  norm_num

/-- The `r = 16` variance bound under the noisy law `noisy5Law`: the average
over the uniform start of the per-start bound. -/
theorem var_Tstat_noisy_le_r16 (S : DNAGenome) (c : Fin 16 → DNA)
    (t : Fin 16 → Fin S.len) (ht : Function.Injective t) (hL : 2 ≤ S.len) :
    (∑ Y : DNARead S.len, noisy5Law S S.len Y *
        (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)) ^ 2)
      ≤ V16 / (S.len : ℝ) := by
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
        ≤ V16 / (S.len : ℝ) := by
    intro ρ
    have hv := var_Tstat_channel_le_r16 c t ht (S.window S.len ρ) hL
    have hm : mT c t (readChannel (1 / 20) (S.window S.len ρ)) =
        (Dcount S c t : ℝ) / (S.len : ℝ) := expect_T_clean_eq_Dcount S c t ht ρ
    rwa [hm] at hv
  calc (1 / (S.len : ℝ)) * ∑ ρ : Fin S.len, ∑ Y : DNARead S.len,
          readChannel (1 / 20) (S.window S.len ρ) Y *
            (Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)) ^ 2
      ≤ (1 / (S.len : ℝ)) * ∑ _ρ : Fin S.len, V16 / (S.len : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun ρ _ => hper ρ)
    _ = V16 / (S.len : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-! ## Per-coordinate Bernstein tail at `r = 16` -/

/-- **Per-coordinate Bernstein tail** for a `16`-mer query at deviation
`1/(2L)`: `Pr[(n)/(2L) <= |sum_i (T_i - D/L)|] <= 2 exp(-n/(C_16 L))`. -/
theorem per_query_tail16 (S : DNAGenome) (c : Fin 16 → DNA)
    (t : Fin 16 → Fin S.len) (ht : Function.Injective t) (hL : 2 ≤ S.len)
    (n : ℕ) :
    eventProb (noisy5Law S S.len) n
      (fun R : Fin n → DNARead S.len =>
        (n : ℝ) / (2 * (S.len : ℝ)) ≤
          |∑ i, (Tstat c t (R i) - (Dcount S c t : ℝ) / (S.len : ℝ))|)
      ≤ 2 * Real.exp (-((n : ℝ) / (C16 * (S.len : ℝ)))) := by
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
      |Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ)| ≤ 2 * B16 :=
    fun Y => abs_centered_Tstat16_le c t S Y S.len_pos
  have hvar := var_Tstat_noisy_le_r16 S c t ht hL
  have hM : (0 : ℝ) < 2 * B16 := by
    have := B16_pos; linarith
  have hε : (0 : ℝ) < 1 / (2 * (S.len : ℝ)) := by positivity
  have h2 := bernstein_two_sided (noisy5Law S S.len)
    (fun Y => Tstat c t Y - (Dcount S c t : ℝ) / (S.len : ℝ))
    (noisy5Law_isPmf S S.len) hmean (2 * B16) (V16 / (S.len : ℝ)) hM hbound hvar
    n (1 / (2 * (S.len : ℝ))) hε
  have eS : (n : ℝ) * (1 / (2 * (S.len : ℝ))) = (n : ℝ) / (2 * (S.len : ℝ)) := by
    ring
  rw [eS] at h2
  have e : (-(n : ℝ) * (1 / (2 * (S.len : ℝ))) ^ 2
      / (2 * (V16 / (S.len : ℝ)) + 2 * (2 * B16) * (1 / (2 * (S.len : ℝ))) / 3))
      = (-((n : ℝ) / (C16 * (S.len : ℝ)))) := by
    have hCB : C16 = 8 * V16 + (8 / 3) * B16 := C16_eq
    have hLne : (S.len : ℝ) ≠ 0 := ne_of_gt hLpos
    have h2L : (2 : ℝ) * (S.len : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hCBL : C16 * (S.len : ℝ) ≠ 0 := ne_of_gt (mul_pos C16_pos hLpos)
    have hVL : (0 : ℝ) < V16 / (S.len : ℝ) := div_pos V16_pos hLpos
    have hDpos : (0 : ℝ) < 2 * (V16 / (S.len : ℝ))
        + 2 * (2 * B16) * (1 / (2 * (S.len : ℝ))) / 3 := by
      have t2 : (0 : ℝ) ≤ 2 * (2 * B16) * (1 / (2 * (S.len : ℝ))) / 3 := by
        apply div_nonneg _ (by norm_num)
        apply mul_nonneg _ (div_nonneg (by norm_num) (by linarith))
        linarith [B16_pos]
      linarith [hVL]
    have hDne : 2 * (V16 / (S.len : ℝ))
        + 2 * (2 * B16) * (1 / (2 * (S.len : ℝ))) / 3 ≠ 0 := ne_of_gt hDpos
    rw [hCB]
    field_simp
    ring
  rw [e] at h2
  exact h2

/-! ## Union bound over the `4^16` coordinates -/

/-- There are `4^16` DNA `16`-mers. -/
theorem card_mer16 : Fintype.card (Fin 16 → DNA) = 4 ^ 16 := by
  rw [Fintype.card_fun]
  simp [DNA]

/-- The consecutive-position query `t i = i` at `r = 16`. -/
def consecutive16 {L : ℕ} (h16 : 16 ≤ L) : Fin 16 → Fin L :=
  fun i => ⟨i.val, by have := i.isLt; omega⟩

theorem consecutive16_injective {L : ℕ} (h16 : 16 ≤ L) :
    Function.Injective (consecutive16 h16 : Fin 16 → Fin L) := by
  intro a b hab
  have hv : (consecutive16 h16 a).val = (consecutive16 h16 b).val := congrArg Fin.val hab
  exact Fin.ext hv

/-- The bad event over all `4^16` coordinates: some coordinate deviates by
`1/(2L)` or more. -/
theorem bad16_le (S : DNAGenome) (hL : 2 ≤ S.len) (h16 : 16 ≤ S.len) (n : ℕ) :
    eventProb (noisy5Law S S.len) n
      (fun R => ∃ c : Fin 16 → DNA,
        (n : ℝ) / (2 * (S.len : ℝ)) ≤
          |∑ i, (Tstat c (consecutive16 h16) (R i) -
            (Dcount S c (consecutive16 h16) : ℝ) / (S.len : ℝ))|)
      ≤ (4 ^ 16 : ℝ) * (2 * Real.exp (-((n : ℝ) / (C16 * (S.len : ℝ))))) := by
  refine (DirectSpectrumRecovery.eventProb_exists_le (noisy5Law S S.len)
    (noisy5Law_isPmf S S.len) n (fun c R =>
      (n : ℝ) / (2 * (S.len : ℝ)) ≤
        |∑ i, (Tstat c (consecutive16 h16) (R i) -
          (Dcount S c (consecutive16 h16) : ℝ) / (S.len : ℝ))|)).trans ?_
  have hsum : (∑ _c : Fin 16 → DNA,
      2 * Real.exp (-((n : ℝ) / (C16 * (S.len : ℝ)))))
      = (4 ^ 16 : ℝ) * (2 * Real.exp (-((n : ℝ) / (C16 * (S.len : ℝ))))) := by
    rw [Finset.sum_const, Finset.card_univ, card_mer16, nsmul_eq_mul]
    norm_num
  rw [← hsum]
  apply Finset.sum_le_sum
  intro c _
  exact per_query_tail16 S c (consecutive16 h16) (consecutive16_injective h16) hL n

/-! ## The rounding gate -/

/-- The inverse-channel estimate of `D_16(S)_c` from `n` reads, rounded. -/
noncomputable def est16 (S : DNAGenome) (h16 : 16 ≤ S.len) (n : ℕ)
    (c : Fin 16 → DNA) (R : Fin n → DNARead S.len) : ℤ :=
  round ((S.len : ℝ) * ((1 / (n : ℝ)) *
    ∑ i, Tstat c (consecutive16 h16) (R i)))

/-- The per-coordinate good event: the average inverse statistic is within
`1/(2L)` of `D_16(S)_c / L`. -/
def Good16 (S : DNAGenome) (h16 : 16 ≤ S.len) (n : ℕ) (c : Fin 16 → DNA)
    (R : Fin n → DNARead S.len) : Prop :=
  |∑ i, (Tstat c (consecutive16 h16) (R i) -
    (Dcount S c (consecutive16 h16) : ℝ) / (S.len : ℝ))|
    < (n : ℝ) / (2 * (S.len : ℝ))

/-- On the good event the rounded estimate is exact. -/
theorem est16_eq_of_good (S : DNAGenome) (hL : 2 ≤ S.len) (h16 : 16 ≤ S.len)
    {n : ℕ} (hn : 0 < n) (c : Fin 16 → DNA) (R : Fin n → DNARead S.len)
    (h : Good16 S h16 n c R) :
    est16 S h16 n c R = (Dcount S c (consecutive16 h16) : ℤ) := by
  have hLpos : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply round_eq_of_abs_lt_half
  push_cast
  have halg : (S.len : ℝ) * ((1 / (n : ℝ)) *
        ∑ i, Tstat c (consecutive16 h16) (R i))
      - (Dcount S c (consecutive16 h16) : ℝ)
      = ((S.len : ℝ) / (n : ℝ)) *
        ∑ i, (Tstat c (consecutive16 h16) (R i) -
          (Dcount S c (consecutive16 h16) : ℝ) / (S.len : ℝ)) := by
    have hsum : (∑ i : Fin n, (Tstat c (consecutive16 h16) (R i) -
          (Dcount S c (consecutive16 h16) : ℝ) / (S.len : ℝ)))
        = (∑ i : Fin n, Tstat c (consecutive16 h16) (R i))
          - (n : ℝ) * ((Dcount S c (consecutive16 h16) : ℝ) / (S.len : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    field_simp
    try ring
  rw [halg, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.len : ℝ) / (n : ℝ))]
  calc ((S.len : ℝ) / (n : ℝ)) *
        |∑ i, (Tstat c (consecutive16 h16) (R i) -
          (Dcount S c (consecutive16 h16) : ℝ) / (S.len : ℝ))|
      < ((S.len : ℝ) / (n : ℝ)) * ((n : ℝ) / (2 * (S.len : ℝ))) :=
        mul_lt_mul_of_pos_left h (by positivity)
    _ = 1 / 2 := by field_simp

/-- **The gate.** If the union-bound budget is at most `δ`, then with
probability at least `1 - δ` every one of the `4^16` rounded inverse-channel
estimates equals the true `16`-mer count of `S`. -/
theorem gate16 (S : DNAGenome) (hL : 2 ≤ S.len) (h16 : 16 ≤ S.len)
    {δ : ℝ} (_hδ0 : 0 < δ) {n : ℕ} (hn : 0 < n)
    (hgate : (4 ^ 16 : ℝ) *
      (2 * Real.exp (-((n : ℝ) / (C16 * (S.len : ℝ))))) ≤ δ) :
    1 - δ ≤ eventProb (noisy5Law S S.len) n
      (fun R => ∀ c : Fin 16 → DNA,
        est16 S h16 n c R = (Dcount S c (consecutive16 h16) : ℤ)) := by
  have hbad := bad16_le S hL h16 n
  have hcompl := eventProb_compl (noisy5Law S S.len) (noisy5Law_isPmf S S.len) n
    (fun R => ∃ c : Fin 16 → DNA,
      (n : ℝ) / (2 * (S.len : ℝ)) ≤
        |∑ i, (Tstat c (consecutive16 h16) (R i) -
          (Dcount S c (consecutive16 h16) : ℝ) / (S.len : ℝ))|)
  have hcongr : eventProb (noisy5Law S S.len) n
        (fun R => ¬ ∃ c : Fin 16 → DNA,
          (n : ℝ) / (2 * (S.len : ℝ)) ≤
            |∑ i, (Tstat c (consecutive16 h16) (R i) -
              (Dcount S c (consecutive16 h16) : ℝ) / (S.len : ℝ))|)
      = eventProb (noisy5Law S S.len) n
        (fun R => ∀ c : Fin 16 → DNA, Good16 S h16 n c R) := by
    apply eventProb_congr
    intro R
    constructor
    · intro h c
      by_contra hc
      exact h ⟨c, not_lt.mp hc⟩
    · rintro h ⟨c, hc⟩
      have hlt : |∑ i, (Tstat c (consecutive16 h16) (R i) -
          (Dcount S c (consecutive16 h16) : ℝ) / (S.len : ℝ))|
          < (n : ℝ) / (2 * (S.len : ℝ)) := h c
      linarith
  have hlow : 1 - δ ≤ eventProb (noisy5Law S S.len) n
        (fun R => ¬ ∃ c : Fin 16 → DNA,
          (n : ℝ) / (2 * (S.len : ℝ)) ≤
            |∑ i, (Tstat c (consecutive16 h16) (R i) -
              (Dcount S c (consecutive16 h16) : ℝ) / (S.len : ℝ))|) := by
    linarith
  calc 1 - δ ≤ eventProb (noisy5Law S S.len) n
        (fun R => ¬ ∃ c : Fin 16 → DNA,
          (n : ℝ) / (2 * (S.len : ℝ)) ≤
            |∑ i, (Tstat c (consecutive16 h16) (R i) -
              (Dcount S c (consecutive16 h16) : ℝ) / (S.len : ℝ))|) := hlow
    _ = eventProb (noisy5Law S S.len) n
        (fun R => ∀ c : Fin 16 → DNA, Good16 S h16 n c R) := hcongr
    _ ≤ eventProb (noisy5Law S S.len) n
        (fun R => ∀ c : Fin 16 → DNA,
          est16 S h16 n c R = (Dcount S c (consecutive16 h16) : ℤ)) := by
        unfold eventProb
        apply Finset.sum_le_sum
        intro R _
        have hnn := tupleLikelihood_nonneg (noisy5Law S S.len) n R
          (noisy5Law_isPmf S S.len).1
        by_cases hE : (∀ c : Fin 16 → DNA, Good16 S h16 n c R)
        · have hF : (∀ c : Fin 16 → DNA,
              est16 S h16 n c R = (Dcount S c (consecutive16 h16) : ℤ)) :=
            fun c => est16_eq_of_good S hL h16 hn c R (hE c)
          simp [hE, hF]
        · by_cases hF : (∀ c : Fin 16 → DNA,
              est16 S h16 n c R = (Dcount S c (consecutive16 h16) : ℤ))
          · simp [hE, hF, hnn]
          · simp [hE, hF]

/-! ## Threshold forms -/

/-- A rational upper bound for the `r = 16` Bernstein constant. -/
theorem alpha5_pow32_le : alpha5 ^ 32 ≤ 5.32 := by
  unfold alpha5
  norm_num

theorem alpha5_pow16_le : alpha5 ^ 16 ≤ 2.31 := by
  unfold alpha5
  norm_num

theorem C16_le : C16 ≤ 11000 := by
  unfold C16 V16 B16
  have h32 := alpha5_pow32_le
  have h16 := alpha5_pow16_le
  linarith

theorem log_two_le : Real.log 2 ≤ 7 / 10 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

theorem log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

/-- The gate threshold is dominated by the note's `T16` term
`30000 L (u+24)` for `u >= 3`. -/
theorem C16_log_threshold_le (u : ℝ) (hu : 3 ≤ u) :
    C16 * (Real.log 2 + 16 * Real.log 4 + u * Real.log 2) ≤ 30000 * (u + 24) := by
  have hlog2 := log_two_le
  have hlog4 : Real.log 4 ≤ 7 / 5 := by
    rw [log_four_eq]
    linarith
  have hlog2pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlog4pos : 0 ≤ Real.log 4 := (Real.log_pos (by norm_num)).le
  have hu0 : 0 ≤ u := by linarith
  have hT : Real.log 2 + 16 * Real.log 4 + u * Real.log 2
      ≤ 7 / 10 + 16 * (7 / 5) + u * (7 / 10) := by
    have h1 : u * Real.log 2 ≤ u * (7 / 10) := mul_le_mul_of_nonneg_left hlog2 hu0
    have h2 : (16 : ℝ) * Real.log 4 ≤ 16 * (7 / 5) :=
      mul_le_mul_of_nonneg_left hlog4 (by norm_num)
    linarith
  have hTpos : 0 ≤ Real.log 2 + 16 * Real.log 4 + u * Real.log 2 := by
    have : 0 ≤ u * Real.log 2 := mul_nonneg hu0 hlog2pos
    linarith
  have hC := C16_le
  calc C16 * (Real.log 2 + 16 * Real.log 4 + u * Real.log 2)
      ≤ 11000 * (7 / 10 + 16 * (7 / 5) + u * (7 / 10)) :=
        mul_le_mul hC hT hTpos (by norm_num)
    _ ≤ 30000 * (u + 24) := by nlinarith

/-- **The gate from an explicit logarithmic threshold.** -/
theorem gate16_of_threshold (S : DNAGenome) (hL : 2 ≤ S.len) (h16 : 16 ≤ S.len)
    {δ : ℝ} (hδ0 : 0 < δ) {n : ℕ} (hn : 0 < n)
    (hnthr : C16 * (S.len : ℝ) *
      (Real.log 2 + 16 * Real.log 4 + Real.log (1 / δ)) ≤ (n : ℝ)) :
    1 - δ ≤ eventProb (noisy5Law S S.len) n
      (fun R => ∀ c : Fin 16 → DNA,
        est16 S h16 n c R = (Dcount S c (consecutive16 h16) : ℤ)) := by
  apply gate16 S hL h16 hδ0 hn
  have hLpos : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
  have hApos : (0 : ℝ) < C16 * (S.len : ℝ) := mul_pos C16_pos hLpos
  have hlog : Real.log (2 * (4 : ℝ) ^ 16) + Real.log (1 / δ)
      = Real.log 2 + 16 * Real.log 4 + Real.log (1 / δ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have hnA : Real.log (2 * (4 : ℝ) ^ 16) + Real.log (1 / δ)
      ≤ (n : ℝ) / (C16 * (S.len : ℝ)) := by
    rw [hlog]
    exact (le_div_iff₀ hApos).mpr (by linarith)
  have hexp : Real.exp (-((n : ℝ) / (C16 * (S.len : ℝ))))
      ≤ δ / (2 * (4 : ℝ) ^ 16) := by
    calc Real.exp (-((n : ℝ) / (C16 * (S.len : ℝ))))
        ≤ Real.exp (-(Real.log (2 * (4 : ℝ) ^ 16) + Real.log (1 / δ))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log (δ / (2 * (4 : ℝ) ^ 16))) := by
          congr 1
          rw [one_div, Real.log_inv]
          have h2 : (0 : ℝ) < 2 * (4 : ℝ) ^ 16 := by positivity
          rw [Real.log_div (ne_of_gt hδ0) (ne_of_gt h2)]
          ring
      _ = δ / (2 * (4 : ℝ) ^ 16) := Real.exp_log (by positivity)
  calc (4 ^ 16 : ℝ) * (2 * Real.exp (-((n : ℝ) / (C16 * (S.len : ℝ)))))
      ≤ (4 : ℝ) ^ 16 * (2 * (δ / (2 * (4 : ℝ) ^ 16))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = δ := by
        field_simp

/-! ## The read count `T16` and the constant `C_0 = 10^18` -/

/-- The note's read count for the order-16 branch:
`T16(u,L) = max(30000 L(u+24), 3*10^11/L)`. -/
noncomputable def T16 (u L : ℝ) : ℝ :=
  max (30000 * L * (u + 24)) (3 * 10 ^ 11 / L)

/-- The note's constant `C_0 = 10^18`. -/
noncomputable def C016 : ℝ := 10 ^ 18

/-- **The gate from the note's `T16`**: at `u >= 3`, `n >= T16(u,L)` and
`log(1/delta) <= u log 2` suffice. -/
theorem gate16_of_T16 (S : DNAGenome) (hL : 2 ≤ S.len) (h16 : 16 ≤ S.len)
    {δ : ℝ} (hδ0 : 0 < δ) {u : ℝ} (hu : 3 ≤ u)
    (hδu : Real.log (1 / δ) ≤ u * Real.log 2)
    {n : ℕ} (hn : 0 < n) (hnT : T16 u (S.len : ℝ) ≤ (n : ℝ)) :
    1 - δ ≤ eventProb (noisy5Law S S.len) n
      (fun R => ∀ c : Fin 16 → DNA,
        est16 S h16 n c R = (Dcount S c (consecutive16 h16) : ℤ)) := by
  apply gate16_of_threshold S hL h16 hδ0 hn
  have hLpos : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
  have hT := C16_log_threshold_le u hu
  have hTL : Real.log 2 + 16 * Real.log 4 + Real.log (1 / δ)
      ≤ Real.log 2 + 16 * Real.log 4 + u * Real.log 2 := by linarith
  have hn30000 : 30000 * (S.len : ℝ) * (u + 24) ≤ (n : ℝ) :=
    (le_max_left _ _).trans hnT
  calc C16 * (S.len : ℝ) * (Real.log 2 + 16 * Real.log 4 + Real.log (1 / δ))
      ≤ C16 * (S.len : ℝ) * (Real.log 2 + 16 * Real.log 4 + u * Real.log 2) := by
        apply mul_le_mul_of_nonneg_left hTL (mul_nonneg C16_pos.le hLpos.le)
    _ = (S.len : ℝ) * (C16 * (Real.log 2 + 16 * Real.log 4 + u * Real.log 2)) := by
        ring
    _ ≤ (S.len : ℝ) * (30000 * (u + 24)) :=
        mul_le_mul_of_nonneg_left hT hLpos.le
    _ = 30000 * (S.len : ℝ) * (u + 24) := by ring
    _ ≤ (n : ℝ) := hn30000

/-- `2 <= log L` for `L >= 16`, from `log 2 >= 0.693`. -/
theorem two_le_log {L : ℝ} (hL : 16 ≤ L) : 2 ≤ Real.log L := by
  have h16 : Real.log 16 ≤ Real.log L := Real.log_le_log (by norm_num) hL
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h16' : (2 : ℝ) ≤ Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast
    linarith
  linarith

/-- **The arithmetic half of the note's scale comparison.** For `L >= 16` and
`u >= 3`, `T16(u,L) <= C_0 * 10^-8 L (u + log L)`. The lower bound
`10^-8 L (t + log L) <= N*` of source note (I-YARD) is imported audited and
is not formalized here, so this is not a statement about `N*` itself. -/
theorem T16_le_C016_mul_scale {u L : ℝ} (hL : 16 ≤ L) (hu : 3 ≤ u) :
    T16 u L ≤ C016 * ((1 / 10 ^ 8) * L * (u + Real.log L)) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hlog := two_le_log hL
  have hu0 : 0 ≤ u := by linarith
  have huL : 0 ≤ u + Real.log L := by linarith
  unfold T16 C016
  apply max_le
  · have hcoef : 30000 * (u + 24) ≤ 10 ^ 10 * (u + Real.log L) := by
      have h1 : u + 24 ≤ 9 * (u + Real.log L) := by nlinarith
      have h2 : (30000 : ℝ) * (u + 24) ≤ 30000 * (9 * (u + Real.log L)) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      have h3 : (30000 : ℝ) * 9 ≤ 10 ^ 10 := by norm_num
      have h4 : (30000 : ℝ) * (9 * (u + Real.log L))
          ≤ 10 ^ 10 * (u + Real.log L) := by
        rw [show (30000 : ℝ) * (9 * (u + Real.log L))
            = (30000 * 9) * (u + Real.log L) by ring]
        exact mul_le_mul_of_nonneg_right h3 huL
      linarith
    calc (30000 : ℝ) * L * (u + 24) = (30000 * (u + 24)) * L := by ring
      _ ≤ (10 ^ 10 * (u + Real.log L)) * L :=
          mul_le_mul_of_nonneg_right hcoef hL0.le
      _ = 10 ^ 18 * ((1 / 10 ^ 8) * L * (u + Real.log L)) := by ring
  · rw [div_le_iff₀ hL0]
    have hL2 : (256 : ℝ) ≤ L ^ 2 := by nlinarith
    have huL5 : (5 : ℝ) ≤ u + Real.log L := by linarith
    have hprod : (0 : ℝ) ≤ L ^ 2 * (u + Real.log L) := by positivity
    have hkey : (3 : ℝ) * 10 ^ 11 ≤ 10 ^ 10 * (L ^ 2 * (u + Real.log L)) := by
      have h1 : (10 : ℝ) ^ 10 * 256 ≤ 10 ^ 10 * L ^ 2 := by
        exact mul_le_mul_of_nonneg_left hL2 (by norm_num)
      have h2 : (10 : ℝ) ^ 10 * 256 * 5 ≤ 10 ^ 10 * L ^ 2 * (u + Real.log L) := by
        calc (10 : ℝ) ^ 10 * 256 * 5 = (10 ^ 10 * 256) * 5 := by ring
          _ ≤ (10 ^ 10 * L ^ 2) * 5 := mul_le_mul_of_nonneg_right h1 (by norm_num)
          _ ≤ (10 ^ 10 * L ^ 2) * (u + Real.log L) :=
              mul_le_mul_of_nonneg_left huL5 (by positivity)
      nlinarith
    calc (3 : ℝ) * 10 ^ 11
        ≤ 10 ^ 10 * (L ^ 2 * (u + Real.log L)) := hkey
      _ = 10 ^ 18 * ((1 / 10 ^ 8) * L * (u + Real.log L)) * L := by ring

end

end AssemblyP1.X10K16Sample
