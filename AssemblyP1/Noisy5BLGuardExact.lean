import AssemblyP1.Noisy5BLGuardQ7

/-!
# Exact integer decisions for the stages of the guard `Psi_U'` (#506 milestone 3)

Every threshold comparison of `Psi_U'` is of the form `q <= c + sqrt t` or
`|q - c| <= sqrt t` with rational `q`, `c` and `t >= 0`.  This module

* proves the two squaring rules
  `q - c <= sqrt t <-> q - c <= 0 or (q-c)^2 <= t` and
  `|q - c| <= sqrt t <-> (q-c)^2 <= t`;
* represents each statistic of the guard as an exact rational
  `num / den` (integer numerator, positive natural denominator), with the
  identity to the real-valued definition of the guard proved verbatim;
* defines the exact integer comparison (a bounded number of word operations)
  and proves it decides the same predicate as the real-valued definition.

The stages covered are named per section; what is not covered is listed in
`AssemblyP1.Noisy5BLGuardCost`.  Nothing here is a runtime statement.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardExact

open Finset
open scoped BigOperators

open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.Noisy5BLGuardRandom
open AssemblyP1.Noisy5BLGuardRandomRepair
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLStatistic
open AssemblyP1.ResearchQuestions
open AssemblyP1.SourceFaithfulIs

noncomputable section

/-! ## 1. The two squaring rules -/

/-- `x <= sqrt t` is decided exactly by `x <= 0` or `x^2 <= t` (for `t >= 0`):
if `x <= 0` the left side holds because `sqrt t >= 0`; if `x > 0` both sides
are equivalent to `x^2 <= t`. -/
theorem le_sqrt_iff (x t : ℝ) (ht : 0 ≤ t) :
    x ≤ Real.sqrt t ↔ x ≤ 0 ∨ x ^ 2 ≤ t := by
  constructor
  · intro h
    by_cases hx : x ≤ 0
    · exact Or.inl hx
    · right
      have h0 : 0 ≤ x := le_of_lt (not_le.mp hx)
      have h1 : x ^ 2 ≤ (Real.sqrt t) ^ 2 := pow_le_pow_left₀ h0 h 2
      rwa [Real.sq_sqrt ht] at h1
  · intro h
    rcases h with h | h
    · exact h.trans (Real.sqrt_nonneg t)
    · calc x ≤ |x| := le_abs_self x
        _ = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt h

/-- `|x| <= sqrt t` is decided exactly by `x^2 <= t` (for `t >= 0`). -/
theorem abs_le_sqrt_iff (x t : ℝ) (ht : 0 ≤ t) :
    |x| ≤ Real.sqrt t ↔ x ^ 2 ≤ t := by
  rw [← Real.sqrt_sq_eq_abs]
  rw [Real.sqrt_le_sqrt_iff (by positivity)]

/-! ## 2. Exact rationals and their integer comparisons -/

/-- A rational `num / den` with an integer numerator and a positive natural
denominator.  Every statistic of the guard has this shape. -/
structure Frac where
  num : ℤ
  den : ℕ
  den_pos : 0 < den
  deriving DecidableEq, Repr

/-- The real value of an exact fraction. -/
def Frac.val (f : Frac) : ℝ := (f.num : ℝ) / (f.den : ℝ)

theorem Frac.den_pos_real (f : Frac) : (0 : ℝ) < (f.den : ℝ) := by
  exact_mod_cast f.den_pos

/-- The exact integer test `num <= 0` for `q <= 0`. -/
def Frac.leZero (f : Frac) : Bool := decide (f.num ≤ 0)

theorem Frac.leZero_iff (f : Frac) : f.leZero = true ↔ f.val ≤ 0 := by
  unfold Frac.leZero Frac.val
  rw [decide_eq_true_eq, div_le_iff₀ f.den_pos_real, zero_mul]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- The exact integer test `num^2 * t.den <= t.num * den^2` for `q^2 <= t`,
valid when `t >= 0` (so `t.num >= 0`). -/
def Frac.sqLe (f t : Frac) : Bool :=
  decide (f.num ^ 2 * (t.den : ℤ) ≤ t.num * (f.den : ℤ) ^ 2)

theorem Frac.sqLe_iff (f t : Frac) (ht : 0 ≤ t.val) :
    f.sqLe t = true ↔ f.val ^ 2 ≤ t.val := by
  have hfd : (0 : ℝ) < (f.den : ℝ) := f.den_pos_real
  have htd : (0 : ℝ) < (t.den : ℝ) := t.den_pos_real
  have htn : (0 : ℝ) ≤ (t.num : ℝ) := by
    have h := mul_nonneg (le_of_lt htd) ht
    have hmul : (t.den : ℝ) * t.val = (t.num : ℝ) := by
      unfold Frac.val
      field_simp
    rwa [hmul] at h
  unfold Frac.sqLe Frac.val
  rw [decide_eq_true_eq, div_pow, div_le_div_iff₀ (by positivity) htd]
  constructor
  · intro h
    have h' : (f.num : ℝ) ^ 2 * (t.den : ℝ) ≤ (t.num : ℝ) * (f.den : ℝ) ^ 2 := by
      exact_mod_cast h
    linarith
  · intro h
    have h' : (f.num : ℝ) ^ 2 * (t.den : ℝ) ≤ (t.num : ℝ) * (f.den : ℝ) ^ 2 := by
      linarith
    exact_mod_cast h'

/-- The decision of `q <= sqrt t` by the two exact integer comparisons. -/
def Frac.leSqrt (f t : Frac) : Bool := f.leZero || f.sqLe t

theorem Frac.leSqrt_iff (f t : Frac) (ht : 0 ≤ t.val) :
    f.leSqrt t = true ↔ f.val ≤ Real.sqrt t.val := by
  unfold Frac.leSqrt
  rw [Bool.or_eq_true, Frac.leZero_iff, Frac.sqLe_iff f t ht]
  exact (le_sqrt_iff _ _ ht).symm

/-- The decision of `|q| <= sqrt t` by the exact integer comparison. -/
def Frac.absLeSqrt (f t : Frac) : Bool := f.sqLe t

theorem Frac.absLeSqrt_iff (f t : Frac) (ht : 0 ≤ t.val) :
    f.absLeSqrt t = true ↔ |f.val| ≤ Real.sqrt t.val := by
  unfold Frac.absLeSqrt
  rw [Frac.sqLe_iff f t ht, abs_le_sqrt_iff _ _ ht]

/-! ## 3. The letter pass: counts, sums and sums of squares -/

/-- Total count of letter `a` over the `n` reads. -/
def letterSum {L n : ℕ} (r : Fin n → DNARead L) (a : DNA) : ℕ :=
  ∑ i : Fin n, readCount (r i) a

/-- Total of squared per-read counts of letter `a` over the `n` reads. -/
def letterSqSum {L n : ℕ} (r : Fin n → DNARead L) (a : DNA) : ℕ :=
  ∑ i : Fin n, (readCount (r i) a) ^ 2

theorem Xbar_eq {L n : ℕ} (r : Fin n → DNARead L) (a : DNA) :
    Xbar r a = (letterSum r a : ℝ) / (n : ℝ) := by
  unfold Xbar letterSum
  push_cast
  ring_nf

theorem sum_sq_sub_mean {L n : ℕ} (hn : 0 < n) (r : Fin n → DNARead L) (a : DNA) :
    ∑ i : Fin n, ((readCount (r i) a : ℝ) - Xbar r a) ^ 2 =
      (letterSqSum r a : ℝ) - (letterSum r a : ℝ) ^ 2 / (n : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hsum : ∑ i : Fin n, (readCount (r i) a : ℝ) = (letterSum r a : ℝ) := by
    unfold letterSum
    push_cast
    rfl
  have hsq : ∑ i : Fin n, (readCount (r i) a : ℝ) ^ 2 = (letterSqSum r a : ℝ) := by
    unfold letterSqSum
    push_cast
    rfl
  have hx : ∀ i : Fin n, ((readCount (r i) a : ℝ) - Xbar r a) ^ 2 =
      (readCount (r i) a : ℝ) ^ 2 + Xbar r a * (Xbar r a - 2 * (readCount (r i) a : ℝ)) := by
    intro i
    ring
  rw [Finset.sum_congr rfl (fun i _ => hx i), Finset.sum_add_distrib, ← Finset.mul_sum, hsq]
  have he : ∑ i : Fin n, (Xbar r a - 2 * (readCount (r i) a : ℝ)) =
      (n : ℝ) * Xbar r a - 2 * (letterSum r a : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [he, Xbar_eq]
  field_simp
  ring

theorem Varhat_eq {L n : ℕ} (hn : 0 < n) (r : Fin n → DNARead L) (a : DNA) :
    Varhat r a =
      ((n : ℝ) * (letterSqSum r a : ℝ) - (letterSum r a : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  unfold Varhat
  rw [sum_sq_sub_mean hn]
  field_simp

theorem Vhat_eq {L n : ℕ} (hn : 2 ≤ n) (r : Fin n → DNARead L) (a : DNA) :
    Vhat r a =
      ((n : ℝ) * (letterSqSum r a : ℝ) - (letterSum r a : ℝ) ^ 2) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ne_of_gt (by linarith)
  unfold Vhat
  rw [sum_sq_sub_mean (by omega)]
  field_simp

theorem Ustat_eq {L n : ℕ} (hn : 2 ≤ n) (r : Fin n → DNARead L) :
    Ustat r =
      ((∑ a : DNA, ((n : ℝ) * (letterSqSum r a : ℝ) - (letterSum r a : ℝ) ^ 2))) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [Ustat_eq_sum_Vhat]
  simp_rw [Vhat_eq hn]
  rw [← Finset.sum_div]

/-! ## 4. Stage `(V)`: the per-letter variance test -/

/-- The exact fractional form of `Varhat r a - Va g a`. -/
def varDiff {L n : ℕ} (hn : 0 < n) (g : DNARead L) (r : Fin n → DNARead L)
    (a : DNA) : Frac where
  num := 3600 * ((n : ℤ) * (letterSqSum r a : ℤ) - (letterSum r a : ℤ) ^ 2) -
    (n : ℤ) ^ 2 * (112 * (readCount g a : ℤ) + 59 * (L : ℤ))
  den := 3600 * n ^ 2
  den_pos := Nat.mul_pos (by decide) (Nat.pow_pos hn)

/-- The exact fractional form of `tau_V^2 = 36 L^2 (0.05 L v / n) = 9 L^3 v / (5 n)`. -/
def tauVSq (L n v : ℕ) (hn : 0 < n) : Frac where
  num := 9 * (L : ℤ) ^ 3 * (v : ℤ)
  den := 5 * n
  den_pos := Nat.mul_pos (by decide) hn

theorem Va_eq {L : ℕ} (g : DNARead L) (a : DNA) :
    Va g a = (112 * (readCount g a : ℝ) + 59 * (L : ℝ)) / 3600 := by
  unfold Va
  have h1 : ((L - readCount g a : ℕ) : ℝ) = (L : ℝ) - (readCount g a : ℝ) := by
    rw [Nat.cast_sub (readCount_le g a)]
  rw [h1]
  ring

theorem varDiff_val {L n : ℕ} (hn : 0 < n) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) :
    (varDiff hn g r a).val = Varhat r a - Va g a := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  unfold Frac.val varDiff
  rw [Varhat_eq hn, Va_eq]
  push_cast
  field_simp

theorem tauVSq_val {L n v : ℕ} (hn : 0 < n) :
    (tauVSq L n v hn).val = tauV L n v ^ 2 := by
  have h005 : (0.05 : ℝ) = 1 / 20 := by norm_num
  unfold Frac.val tauVSq
  rw [tauV_sq, h005]
  push_cast
  ring

/-- The exact integer decision of the `(V)` coordinate for letter `a`. -/
def varOK {L n : ℕ} (hn : 0 < n) (v : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) : Bool :=
  (varDiff hn g r a).leSqrt (tauVSq L n v hn)

theorem varOK_iff {L n : ℕ} (hn : 0 < n) (v : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) :
    varOK hn v g r a = true ↔ Varhat r a ≤ Va g a + tauV L n v := by
  unfold varOK
  have ht : 0 ≤ (tauVSq L n v hn).val := by
    rw [tauVSq_val hn]
    exact sq_nonneg _
  rw [Frac.leSqrt_iff _ _ ht, varDiff_val hn, tauVSq_val hn,
    Real.sqrt_sq (tauV_nonneg L n v)]
  constructor <;> intro h <;> linarith [h]

/-- The `(V)` conjunct as an exact integer decision. -/
def vConjOK {L n : ℕ} (hn : 0 < n) (v : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) : Bool :=
  decide (∀ a : DNA, varOK hn v g r a = true)

theorem vConjOK_iff {L n : ℕ} (hn : 0 < n) (v : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) :
    vConjOK hn v g r = true ↔ Vconj v g r := by
  unfold vConjOK Vconj
  rw [decide_eq_true_eq]
  exact forall_congr' (fun a => varOK_iff hn v g r a)

/-! ## 5. Stage `(U')`: the variance-excess decision -/

theorem Theta_eq (L : ℕ) : Theta L = 37 * (L : ℝ) / 180 := by
  unfold Theta
  ring

/-- The exact integer decision of `U' <= Theta`. -/
def uOK {L n : ℕ} (r : Fin n → DNARead L) : Bool :=
  decide (180 * ∑ a : DNA,
      ((n : ℤ) * (letterSqSum r a : ℤ) - (letterSum r a : ℤ) ^ 2) ≤
    37 * (L : ℤ) * (n : ℤ) * ((n : ℤ) - 1))

theorem uOK_iff {L n : ℕ} (hn : 2 ≤ n) (r : Fin n → DNARead L) :
    uOK r = true ↔ Udecide r = true := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  unfold uOK Udecide
  rw [decide_eq_true_eq, decide_eq_true_eq, Ustat_eq hn, Theta_eq]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  constructor
  · intro h
    have hR : (180 : ℝ) * ∑ a : DNA,
        ((n : ℝ) * (letterSqSum r a : ℝ) - (letterSum r a : ℝ) ^ 2) ≤
        37 * (L : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
      exact_mod_cast h
    linarith [hR]
  · intro h
    have hR : (180 : ℝ) * ∑ a : DNA,
        ((n : ℝ) * (letterSqSum r a : ℝ) - (letterSum r a : ℝ) ^ 2) ≤
        37 * (L : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
      linarith [h]
    exact_mod_cast hR

/-! ## 6. Stage `(UM)`: the letter-mean test -/

/-- The exact fractional form of `Xbar r a / L - (lam5 * readFreq g a + 1/60)`. -/
def umDiff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) : Frac where
  num := 900 * (letterSum r a : ℤ) - 840 * (n : ℤ) * (readCount g a : ℤ) -
    15 * (n : ℤ) * (L : ℤ)
  den := 900 * n * L
  den_pos := Nat.mul_pos (Nat.mul_pos (by decide) hn) hL

theorem umDiff_val {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) :
    (umDiff hn hL g r a).val =
      Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  unfold Frac.val umDiff lam5 readFreq
  rw [Xbar_eq]
  push_cast
  field_simp
  ring

/-- The exact fractional form of `tau_UM^2 = 256 (u+3) / (n L)`. -/
def tauUMSq (L n u : ℕ) (hn : 0 < n) (hL : 0 < L) : Frac where
  num := 256 * ((u : ℤ) + 3)
  den := n * L
  den_pos := Nat.mul_pos hn hL

theorem tauUMSq_val {L n u : ℕ} (hn : 0 < n) (hL : 0 < L) :
    (tauUMSq L n u hn hL).val = tauUM L n u ^ 2 := by
  unfold Frac.val tauUMSq
  rw [tauUM_sq]
  push_cast
  ring

/-- The exact integer decision of the `(UM)` coordinate for letter `a`. -/
def umOK {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) : Bool :=
  (umDiff hn hL g r a).absLeSqrt (tauUMSq L n u hn hL)

theorem umOK_iff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) :
    umOK hn hL u g r a = true ↔
      |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)| ≤ tauUM L n u := by
  unfold umOK
  have ht : 0 ≤ (tauUMSq L n u hn hL).val := by
    rw [tauUMSq_val hn hL]
    exact sq_nonneg _
  rw [Frac.absLeSqrt_iff _ _ ht, umDiff_val hn hL, tauUMSq_val hn hL,
    Real.sqrt_sq (tauUM_nonneg L n u)]

/-- The `(UM)` conjunct as an exact integer decision. -/
def umConjOK {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) : Bool :=
  decide (∀ a : DNA, umOK hn hL u g r a = true)

theorem umConjOK_iff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) :
    umConjOK hn hL u g r = true ↔ UMconj u g r := by
  unfold umConjOK UMconj
  rw [decide_eq_true_eq]
  exact forall_congr' (fun a => umOK_iff hn hL u g r a)

end

end AssemblyP1.Noisy5BLGuardExact
