import AssemblyP1.Noisy5ChannelAlgebra
import AssemblyP1.FiniteReadRecovery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The `B = L` upper bound at 5% noise: concentration assembly (#506 milestone 3)

This module formalizes the concentration assembly of the audited full-read
upper bound in `docs/research/full-read-nstar-sharp-506.md` §4.1, in the
kernel-checked setting of the repository's exact 5% noisy read law.

The audited note proves `N*(L,L,δ) ≤ 15000·L·(t + ln L)` (`t = log₂(1/δ)`)
via: exact order-`≤ 9` one-hot pattern counts from `n ≥ 14000·L·(t + ln L)`
reads (Bernstein + union bound + rounding), a uniqueness theorem (order-`≤ 9`
moments determine the word up to rotation), and unrestricted search.

Proved here (kernel-checked, with no placeholders or new axioms):

* the exact per-position channel moments driving the per-position decoding
  identity (`channel_expect_score`: `E[M(c,Y) | clean u] = 1[u=c]`;
  `channel_expect_score_sq`; the score bound `M5R_abs_le`);
* the Bernstein numeric core (`eight_bernCB_le`: `8·C_B ≤ 14000` with the
  audited `α = 59/56`, `B₁ = α⁹`, `V₉ = 81·α¹⁸`, `C_B = 8·V₉ + (8/3)·B₁`);
* the query count (`Qcnt_le`: at most `9·4⁹·L⁸` one-hot queries);
* the threshold assembly (`threshold_suffices`: `n ≥ 14000·L·(t + ln L)`
  dominates the union-bound requirement `C_B·L·(ln(2Q) + t·ln 2)`);
* the rounding step (`round_count_eq`, `frontEst_correct`: deviation
  `< 1/(2L)` per query recovers the exact integer count);
* the `14000 → 15000` integer rounding (`ceil_14000_le`, `X_ge_six`);
* the simultaneous-success assembly (`simultaneous_success_of_per_query`):
  a per-query Bernstein tail `2·exp(−n/(C_B·L))` plus the threshold gives
  all-query success with probability `≥ 1 − δ`.

The per-query Bernstein tail itself is an explicit hypothesis
(`hper`): deriving it from the second-moment bound
`Var(T) ≤ V₉/L` in the repository's `eventProb` model remains open, as do
the §4.3 uniqueness theorem and the §4.4 search. No estimator, runtime, or
milestone-2 claim is made here; see the companion note for the precise
remaining gap and the on-paper running-time discussion.
-/

namespace AssemblyP1.Noisy5BLUpperConcentration

open Finset
open SourceFaithfulIs ResearchQuestions
open NoisyReadModel Noisy5ChannelAlgebra FiniteReadRecovery
open scoped BigOperators Classical

/-! ## The real debiasing score and exact channel moments -/

/-- The debiasing score `M(c,y)` of the 5% channel over `ℝ`: `59/56` on a
match, `-1/56` on a mismatch. It is the real cast of `M5`. -/
noncomputable def M5R (a y : DNA) : ℝ := if a = y then 59 / 56 else -1 / 56

/-- The maximal absolute score `α = 59/56`. -/
noncomputable def alpha5 : ℝ := 59 / 56

theorem alpha5_pos : 0 < alpha5 := by unfold alpha5; norm_num

theorem M5R_cast (a y : DNA) : ((M5 a y : ℚ) : ℝ) = M5R a y := by
  unfold M5 M5R
  split_ifs <;> norm_num

theorem baseChannel_cast_K5 (c y : DNA) :
    baseChannel (1 / 20) c y = ((K5 c y : ℚ) : ℝ) :=
  (K5_cast_real c y).symm

/-- One-position unbiasedness over `ℝ`: the score has channel mean `1` at the
prescribed letter and `0` elsewhere. -/
theorem channel_expect_score (c a : DNA) :
    ∑ y : DNA, baseChannel (1 / 20) c y * M5R a y = if c = a then 1 else 0 := by
  have h : ∑ y : DNA, ((K5 c y : ℚ) : ℝ) * ((M5 a y : ℚ) : ℝ) =
      ((∑ y : DNA, K5 c y * M5 a y : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Rat.cast_mul]
  simp_rw [baseChannel_cast_K5, M5R_cast] at h ⊢
  rw [h]
  have hs : ∑ y : DNA, K5 c y * M5 a y = if c = a then 1 else 0 := by
    rw [show (∑ y : DNA, K5 c y * M5 a y) = ∑ y : DNA, K5 c y * M5 y a from
      Finset.sum_congr rfl (fun y _ => by rw [M5_symm a y])]
    exact K5_mul_M5 c a
  rw [hs]
  split_ifs <;> norm_num

/-- Per-position second moment of the score over `ℝ`. -/
theorem channel_expect_score_sq (c a : DNA) :
    ∑ y : DNA, baseChannel (1 / 20) c y * (M5R a y) ^ 2 =
      if c = a then 3307 / 3136 else 59 / 3136 := by
  have h : ∑ y : DNA, ((K5 c y : ℚ) : ℝ) * (((M5 a y : ℚ) : ℝ)) ^ 2 =
      ((∑ y : DNA, K5 c y * (M5 a y) ^ 2 : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Rat.cast_mul, Rat.cast_pow]
  simp_rw [baseChannel_cast_K5, M5R_cast] at h ⊢
  rw [h]
  have hs : ∑ y : DNA, K5 c y * (M5 a y) ^ 2 = if c = a then 3307 / 3136 else 59 / 3136 := by
    have h := chanExp5_debias_sq c a
    unfold chanExp5 debias5 at h
    exact h
  rw [hs]
  split_ifs <;> norm_num

/-- The score is bounded by `α = 59/56`. -/
theorem M5R_abs_le (a y : DNA) : |M5R a y| ≤ alpha5 := by
  unfold M5R alpha5
  split_ifs <;> norm_num

/-! ## Bernstein numeric core (§4.1 constants) -/

/-- `B₁ = α⁹`: uniform bound on `|T_{t,c}|` (orders `r ≤ 9`). -/
noncomputable def bernB1 : ℝ := alpha5 ^ 9

/-- `V₉ = 81·α¹⁸`: variance bound `Var(T) ≤ V₉/L` (`r²α^{2r}` increasing). -/
noncomputable def bernV9 : ℝ := 81 * alpha5 ^ 18

/-- `C_B = 8·V₉ + (8/3)·B₁`: Bernstein union-bound constant. -/
noncomputable def bernCB : ℝ := 8 * bernV9 + (8 / 3) * bernB1

theorem bernCB_pos : 0 < bernCB := by
  unfold bernCB bernV9 bernB1 alpha5; positivity

/-- `8·C_B ≤ 14000` by exact rational arithmetic (`α = 59/56`). -/
theorem eight_bernCB_le : 8 * bernCB ≤ 14000 := by
  unfold bernCB bernV9 bernB1 alpha5; norm_num

/-! ## Query count -/

/-- Number of one-hot queries `Q = ∑_{r≤9} 4^r L^{r-1}` (offset tuples with
`t₁ = 0` number at most `L^{r-1}`). -/
def Qcnt (L : ℕ) : ℕ := ∑ r ∈ Finset.Icc 1 9, 4 ^ r * L ^ (r - 1)

theorem Qcnt_pos (L : ℕ) (_hL : 1 ≤ L) : 0 < Qcnt L := by
  unfold Qcnt
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 9 := by decide
  have hle := Finset.single_le_sum
    (f := fun r => 4 ^ r * L ^ (r - 1)) (fun i _ => Nat.zero_le _) hmem
  have hterm : 4 ^ 1 * L ^ (1 - 1) = 4 := by simp
  linarith [hle, hterm]

theorem Qcnt_le (L : ℕ) (hL : 1 ≤ L) : Qcnt L ≤ 9 * (4 ^ 9 * L ^ 8) := by
  unfold Qcnt
  have hcard : (Finset.Icc 1 9).card = 9 := by decide
  calc ∑ r ∈ Finset.Icc 1 9, 4 ^ r * L ^ (r - 1)
      ≤ ∑ _r ∈ Finset.Icc 1 9, (4 ^ 9 * L ^ 8) := by
        apply Finset.sum_le_sum
        intro r hr
        have hr9 : r ≤ 9 := (Finset.mem_Icc.mp hr).2
        apply Nat.mul_le_mul
        · exact pow_le_pow_right₀ (by norm_num) hr9
        · exact pow_le_pow_right₀ hL (by omega)
    _ = 9 * (4 ^ 9 * L ^ 8) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num

/-! ## Log-threshold algebra -/

/-- `t = log₂(1/δ) ≥ 3` for `0 < δ ≤ 1/8`. -/
theorem t_ge_three (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    3 ≤ Real.log (1 / δ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : (8 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hlog8 : Real.log 8 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h8
  have hlog8' : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [hlog8'] at hlog8
  exact (le_div_iff₀ hlog2).mpr hlog8

/-- `ln(2Q) ≤ 23·ln 2 + 8·ln L` (via `2Q ≤ 2²³·L⁸`, so only `ln 2` is needed). -/
theorem log_twoQ_le (L : ℕ) (hL : 2 ≤ L) :
    Real.log (2 * ((Qcnt L : ℕ) : ℝ)) ≤ 23 * Real.log 2 + 8 * Real.log (L : ℝ) := by
  have hQR : ((Qcnt L : ℕ) : ℝ) ≤ 9 * (4 ^ 9 * (L : ℝ) ^ 8) := by
    exact_mod_cast Qcnt_le L (by omega)
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hQpos : (0 : ℝ) < ((Qcnt L : ℕ) : ℝ) := by
    exact_mod_cast Qcnt_pos L (by omega)
  have h2Q : (2 : ℝ) * ((Qcnt L : ℕ) : ℝ) ≤ (2 : ℝ) ^ 23 * (L : ℝ) ^ 8 := by
    have e : (2 : ℝ) * (9 * (4 ^ 9 * (L : ℝ) ^ 8)) ≤ (2 : ℝ) ^ 23 * (L : ℝ) ^ 8 := by
      have hnum : (2 : ℝ) * (9 * 4 ^ 9) ≤ (2 : ℝ) ^ 23 := by norm_num
      have hL8 : (0 : ℝ) ≤ (L : ℝ) ^ 8 := by positivity
      calc (2 : ℝ) * (9 * (4 ^ 9 * (L : ℝ) ^ 8))
          = ((2 : ℝ) * (9 * 4 ^ 9)) * (L : ℝ) ^ 8 := by ring
        _ ≤ (2 : ℝ) ^ 23 * (L : ℝ) ^ 8 :=
            mul_le_mul_of_nonneg_right hnum hL8
    calc (2 : ℝ) * ((Qcnt L : ℕ) : ℝ)
        ≤ 2 * (9 * (4 ^ 9 * (L : ℝ) ^ 8)) :=
          mul_le_mul_of_nonneg_left hQR (by norm_num)
      _ ≤ (2 : ℝ) ^ 23 * (L : ℝ) ^ 8 := e
  calc Real.log (2 * ((Qcnt L : ℕ) : ℝ))
      ≤ Real.log ((2 : ℝ) ^ 23 * (L : ℝ) ^ 8) :=
        Real.log_le_log (mul_pos (by norm_num) hQpos) h2Q
    _ = 23 * Real.log 2 + 8 * Real.log (L : ℝ) := by
        rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hLne),
          Real.log_pow, Real.log_pow]
        push_cast
        ring

/-- The threshold `n ≥ 14000·L·(t + ln L)` dominates the union-bound
requirement `C_B·L·(ln(2Q) + t·ln 2)`. -/
theorem threshold_suffices (L : ℕ) (hL : 2 ≤ L) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 8) (n : ℝ)
    (hn : 14000 * (L : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤ n) :
    bernCB * (L : ℝ) *
      (Real.log (2 * ((Qcnt L : ℕ) : ℝ)) +
        Real.log (1 / δ) / Real.log 2 * Real.log 2) ≤ n := by
  have ht3 := t_ge_three δ hδ0 hδ
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlnL : 0 ≤ Real.log (L : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hlogQ := log_twoQ_le L hL
  have hCB : 0 ≤ bernCB * (L : ℝ) := mul_nonneg bernCB_pos.le hLr.le
  have ht0 : 0 ≤ Real.log (1 / δ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)) hln2.le
  have e1 : Real.log (1 / δ) / Real.log 2 * Real.log 2 ≤
      (Real.log (1 / δ) / Real.log 2) * 0.7 :=
    mul_le_mul_of_nonneg_left hln2lt.le ht0
  have e2 : (23 : ℝ) * Real.log 2 ≤ 23 * 0.7 :=
    mul_le_mul_of_nonneg_left hln2lt.le (by norm_num)
  have hY : Real.log (2 * ((Qcnt L : ℕ) : ℝ)) +
      Real.log (1 / δ) / Real.log 2 * Real.log 2 ≤
      8 * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) := by
    linarith [hlogQ, ht3, e1, e2]
  have hLX : (0 : ℝ) ≤ (L : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) :=
    mul_nonneg hLr.le (by linarith [ht3, hlnL])
  calc bernCB * (L : ℝ) *
        (Real.log (2 * ((Qcnt L : ℕ) : ℝ)) +
          Real.log (1 / δ) / Real.log 2 * Real.log 2)
      ≤ bernCB * (L : ℝ) *
          (8 * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hY hCB
    _ = (8 * bernCB) * ((L : ℝ) *
          (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ))) := by ring
    _ ≤ 14000 * ((L : ℝ) *
          (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ))) :=
        mul_le_mul_of_nonneg_right eight_bernCB_le hLX
    _ = 14000 * (L : ℝ) *
          (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) := by ring
    _ ≤ n := hn

/-! ## Rounding and the `14000 → 15000` step -/

/-- Deviation `< 1/2` recovers the exact integer by rounding. -/
theorem round_count_eq (x : ℝ) (D : ℕ) (h : |x - (D : ℝ)| < 1 / 2) :
    round x = (D : ℤ) := by
  rw [round_eq_iff, Set.mem_Ico]
  have h1 := abs_lt.mp h
  push_cast
  constructor <;> linarith [h1.1, h1.2]

/-- The audited front-end decision rule: rounded scaled average. -/
noncomputable def frontEst (L : ℕ) (avg : ℝ) : ℤ := round ((L : ℝ) * avg)

/-- Correctness of the front-end rule on the good event
(`|avg − D/L| < 1/(2L)`): it outputs exactly `D`. -/
theorem frontEst_correct (L : ℕ) (hL : 0 < L) (D : ℕ) (avg : ℝ)
    (h : |avg - (D : ℝ) / (L : ℝ)| < 1 / (2 * (L : ℝ))) :
    frontEst L avg = (D : ℤ) := by
  unfold frontEst
  apply round_count_eq
  have hpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hpos
  have e : (L : ℝ) * avg - (D : ℝ) =
      (L : ℝ) * (avg - (D : ℝ) / (L : ℝ)) := by
    field_simp
  have hfin : |(L : ℝ) * avg - (D : ℝ)| < 1 / 2 := by
    rw [e, abs_mul, abs_of_pos hpos]
    calc (L : ℝ) * |avg - (D : ℝ) / (L : ℝ)|
        < (L : ℝ) * (1 / (2 * (L : ℝ))) :=
          mul_lt_mul_of_pos_left h hpos
      _ = 1 / 2 := by field_simp
  exact hfin

/-- `X = L·(t + ln L) ≥ 6` for `L ≥ 2`, `0 < δ ≤ 1/8`. -/
theorem X_ge_six (L : ℕ) (hL : 2 ≤ L) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    6 ≤ (L : ℝ) * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) := by
  have ht3 := t_ge_three δ hδ0 hδ
  have hlnL : 0 ≤ Real.log (L : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 0 ≤ L)
  calc (6 : ℝ) = 2 * (3 + 0) := by norm_num
    _ ≤ (L : ℝ) * (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) :=
      mul_le_mul hL2 (by linarith) (by norm_num) hL0

/-- Integer rounding `⌈14000·X⌉ ≤ 15000·X` for `X ≥ 6`. -/
theorem ceil_14000_le (X : ℝ) (hX : 6 ≤ X) :
    ((⌈14000 * X⌉₊ : ℕ) : ℝ) ≤ 15000 * X := by
  have hX0 : (0 : ℝ) ≤ 14000 * X := by linarith [hX]
  have h1 : ((⌈14000 * X⌉₊ : ℕ) : ℝ) < 14000 * X + 1 :=
    Nat.ceil_lt_add_one hX0
  have h2 : 14000 * X + 1 ≤ 15000 * X := by linarith [hX]
  linarith

/-! ## Union bound over queries -/

/-- Complement law for `eventProb`. -/
theorem eventProb_compl {W : Type*} [Fintype W] (p : W → ℝ) (hp : IsPmf p)
    (n : ℕ) (E : (Fin n → W) → Prop) [DecidablePred E] :
    eventProb p n E + eventProb p n (fun r => ¬ E r) = 1 := by
  classical
  unfold eventProb
  have h1 : ∀ r : Fin n → W, (if E r then tupleLikelihood p n r else 0) +
      (if ¬ E r then tupleLikelihood p n r else 0) = tupleLikelihood p n r := by
    intro r
    by_cases h : E r <;> simp [h]
  calc (∑ r : Fin n → W, (if E r then tupleLikelihood p n r else 0)) +
        (∑ r : Fin n → W, (if ¬ E r then tupleLikelihood p n r else 0))
      = ∑ r : Fin n → W, tupleLikelihood p n r := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun r _ => h1 r)
    _ = 1 := by rw [sum_tupleLikelihood, hp.2, one_pow]

/-- Congruence for `eventProb` under pointwise-logically-equivalent events. -/
theorem eventProb_congr {W : Type*} [Fintype W] (p : W → ℝ) (n : ℕ)
    (E₁ E₂ : (Fin n → W) → Prop) [DecidablePred E₁] [DecidablePred E₂]
    (h : ∀ r, E₁ r ↔ E₂ r) :
    eventProb p n E₁ = eventProb p n E₂ := by
  classical
  unfold eventProb
  apply Finset.sum_congr rfl
  intro r _
  by_cases h1 : E₁ r
  · have h2 : E₂ r := (h r).mp h1
    simp [h1, h2]
  · have h2 : ¬ E₂ r := fun hh => h1 ((h r).mpr hh)
    simp [h1, h2]

/-- Finite union bound for `eventProb` over an explicit query type. -/
theorem eventProb_exists_le {W Q : Type*} [Fintype W] [Fintype Q]
    (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (n : ℕ) (E : Q → (Fin n → W) → Prop)
    [∀ q, DecidablePred (E q)] [DecidablePred (fun r => ∃ q, E q r)] :
    eventProb p n (fun r => ∃ q, E q r) ≤
      ∑ q, eventProb p n (E q) := by
  classical
  unfold eventProb
  have hpt : ∀ r : Fin n → W, (if ∃ q, E q r then tupleLikelihood p n r else 0) ≤
      ∑ q, (if E q r then tupleLikelihood p n r else 0) := by
    intro r
    by_cases h : ∃ q, E q r
    · obtain ⟨q0, hq0⟩ := h
      rw [ite_eq_left (show ∃ q, E q r from ⟨q0, hq0⟩)]
      have hnn : ∀ q ∈ (Finset.univ : Finset Q),
          0 ≤ (if E q r then tupleLikelihood p n r else 0) := by
        intro q _
        by_cases hqq : E q r
        · rw [ite_eq_left hqq]
          exact tupleLikelihood_nonneg p n r hp
        · rw [ite_eq_right hqq]
      have hle := Finset.single_le_sum hnn (Finset.mem_univ q0)
      rw [ite_eq_left hq0] at hle
      exact hle
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg (fun q _ => by
        by_cases hqq : E q r
        · simp [hqq, tupleLikelihood_nonneg p n r hp]
        · simp [hqq])
  calc (∑ r : Fin n → W, (if ∃ q, E q r then tupleLikelihood p n r else 0))
      ≤ ∑ r : Fin n → W, ∑ q, (if E q r then tupleLikelihood p n r else 0) :=
        Finset.sum_le_sum (fun r _ => hpt r)
    _ = ∑ q, ∑ r : Fin n → W, (if E q r then tupleLikelihood p n r else 0) :=
        Finset.sum_comm

/-! ## Simultaneous-success assembly -/

set_option maxHeartbeats 1600000 in
/-- All-query success from a per-query Bernstein tail plus the audited
threshold. The per-query tail `2·exp(−n/(C_B·L))` is the remaining
Bernstein step (§4.1 variance-to-tail); everything else — threshold,
union bound, rounding interface — is proved here. -/
theorem simultaneous_success_of_per_query {W Q : Type*} [Fintype W] [Fintype Q]
    (p : W → ℝ) (hp : IsPmf p) (n : ℕ)
    (G : Q → (Fin n → W) → Prop) [∀ q, DecidablePred (G q)]
    (L : ℕ) (hL : 2 ≤ L) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    (hcard : Fintype.card Q ≤ Qcnt L)
    (hper : ∀ q, eventProb p n (fun r => ¬ G q r) ≤
      2 * Real.exp (-((n : ℝ) / (bernCB * (L : ℝ)))))
    (hn : 14000 * (L : ℝ) *
      (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤ (n : ℝ)) :
    1 - δ ≤ eventProb p n (fun r => ∀ q, G q r) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2ne : Real.log 2 ≠ 0 := ne_of_gt hln2
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hCBL : (0 : ℝ) < bernCB * (L : ℝ) := mul_pos bernCB_pos hLr
  have hthr := threshold_suffices L hL δ hδ0 hδ (n : ℝ) hn
  have hδne : δ ≠ 0 := ne_of_gt hδ0
  -- Per-query tail in `δ / card` form.
  have hstep : ∀ q : Q, eventProb p n (fun r => ¬ G q r) ≤
      δ / (Fintype.card Q : ℝ) := by
    by_cases hm0 : Fintype.card Q = 0
    · intro q
      have hq : q ∈ (∅ : Finset Q) := by
        have hu : (Finset.univ : Finset Q) = ∅ := Finset.card_eq_zero.mp hm0
        rw [← hu]
        exact Finset.mem_univ q
      exact absurd hq (Finset.notMem_empty q)
    · have hm1 : 1 ≤ Fintype.card Q := Nat.one_le_iff_ne_zero.mpr hm0
      have hmR : (0 : ℝ) < (Fintype.card Q : ℕ) := by exact_mod_cast hm1
      have hmne : ((Fintype.card Q : ℕ) : ℝ) ≠ 0 := ne_of_gt hmR
      have hlogm : Real.log (2 * (Fintype.card Q : ℕ)) ≤
          Real.log (2 * ((Qcnt L : ℕ) : ℝ)) :=
        Real.log_le_log (mul_pos (by norm_num) hmR)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num))
      have hYn : Real.log (2 * (Fintype.card Q : ℕ)) +
          Real.log (1 / δ) / Real.log 2 * Real.log 2 ≤
          ((n : ℝ) / (bernCB * (L : ℝ))) := by
        have h1 : (bernCB * (L : ℝ)) *
            (Real.log (2 * (Fintype.card Q : ℕ)) +
              Real.log (1 / δ) / Real.log 2 * Real.log 2) ≤ (n : ℝ) := by
          calc (bernCB * (L : ℝ)) *
                (Real.log (2 * (Fintype.card Q : ℕ)) +
                  Real.log (1 / δ) / Real.log 2 * Real.log 2)
              ≤ (bernCB * (L : ℝ)) *
                  (Real.log (2 * ((Qcnt L : ℕ) : ℝ)) +
                    Real.log (1 / δ) / Real.log 2 * Real.log 2) := by
                apply mul_le_mul_of_nonneg_left _ hCBL.le
                linarith [hlogm]
            _ ≤ (n : ℝ) := hthr
        exact (le_div_iff₀ hCBL).mpr (by linarith [h1])
      have ht2 : Real.log (1 / δ) / Real.log 2 * Real.log 2 =
          Real.log (1 / δ) := div_mul_cancel₀ _ hln2ne
      have h2m : (2 : ℝ) * (Fintype.card Q : ℕ) ≠ 0 :=
        ne_of_gt (mul_pos (by norm_num) hmR)
      have hmain : -(Real.log (2 * (Fintype.card Q : ℕ)) +
          Real.log (1 / δ) / Real.log 2 * Real.log 2) =
          Real.log (δ / (2 * (Fintype.card Q : ℕ))) := by
        rw [ht2]
        have e : Real.log ((2 * (Fintype.card Q : ℕ)) / δ) =
            Real.log (2 * (Fintype.card Q : ℕ)) + Real.log (1 / δ) := by
          rw [Real.log_div h2m hδne, one_div, Real.log_inv, sub_eq_add_neg]
        rw [← e, ← Real.log_inv]
        congr 1
        rw [inv_div]
      have hpos : (0 : ℝ) < δ / (2 * (Fintype.card Q : ℕ)) :=
        div_pos hδ0 (mul_pos (by norm_num) hmR)
      have hexp : Real.exp (-(((n : ℝ) / (bernCB * (L : ℝ))))) ≤
          δ / (2 * (Fintype.card Q : ℕ)) := by
        calc Real.exp (-(((n : ℝ) / (bernCB * (L : ℝ)))))
            ≤ Real.exp (-(Real.log (2 * (Fintype.card Q : ℕ)) +
                Real.log (1 / δ) / Real.log 2 * Real.log 2)) :=
              Real.exp_le_exp.mpr (by linarith [hYn])
          _ = Real.exp (Real.log (δ / (2 * (Fintype.card Q : ℕ)))) := by
              rw [hmain]
          _ = δ / (2 * (Fintype.card Q : ℕ)) := Real.exp_log hpos
      intro q
      calc eventProb p n (fun r => ¬ G q r)
          ≤ 2 * Real.exp (-(((n : ℝ) / (bernCB * (L : ℝ))))) := hper q
        _ ≤ 2 * (δ / (2 * (Fintype.card Q : ℕ))) :=
            mul_le_mul_of_nonneg_left hexp (by norm_num)
        _ = δ / (Fintype.card Q : ℕ) := by field_simp
  -- Union over queries.
  have hPe : eventProb p n (fun r => ∃ q, ¬ G q r) ≤ δ := by
    have h1 := eventProb_exists_le p hp.1 n (fun q r => ¬ G q r)
    have h2 : (∑ q : Q, eventProb p n (fun r => ¬ G q r)) ≤ δ := by
      by_cases hm0 : Fintype.card Q = 0
      · have hempty : (∑ q : Q, eventProb p n (fun r => ¬ G q r)) = 0 := by
          simp [Finset.card_eq_zero.mp hm0]
        rw [hempty]
        exact hδ0.le
      · have hmne : ((Fintype.card Q : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.pos_of_ne_zero hm0).ne'
        calc (∑ q : Q, eventProb p n (fun r => ¬ G q r))
            ≤ ∑ _q : Q, (δ / (Fintype.card Q : ℕ)) :=
              Finset.sum_le_sum (fun q _ => hstep q)
          _ = δ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_div_cancel₀ _ hmne]
    exact h1.trans h2
  have hcompl := eventProb_compl p hp n (fun r => ∃ q, ¬ G q r)
  have hgood : eventProb p n (fun r => ∀ q, G q r) =
      eventProb p n (fun r => ¬ ∃ q, ¬ G q r) :=
    eventProb_congr p n (fun r => ∀ q, G q r) (fun r => ¬ ∃ q, ¬ G q r)
      (fun r => ⟨fun h hex => by
                  obtain ⟨q, hq⟩ := hex
                  exact hq (h q),
               fun h q => Classical.byContradiction (fun hq => h ⟨q, hq⟩)⟩)
  linarith [hPe, hcompl, hgood]

#print axioms M5R_cast
#print axioms baseChannel_cast_K5
#print axioms channel_expect_score
#print axioms channel_expect_score_sq
#print axioms M5R_abs_le
#print axioms bernCB_pos
#print axioms eight_bernCB_le
#print axioms Qcnt_pos
#print axioms Qcnt_le
#print axioms t_ge_three
#print axioms log_twoQ_le
#print axioms threshold_suffices
#print axioms round_count_eq
#print axioms frontEst_correct
#print axioms X_ge_six
#print axioms ceil_14000_le
#print axioms eventProb_compl
#print axioms eventProb_congr
#print axioms eventProb_exists_le
#print axioms simultaneous_success_of_per_query

end AssemblyP1.Noisy5BLUpperConcentration
