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
open AssemblyP1.Noisy5BLUpperConcentration
open AssemblyP1.Noisy5BLGuardQ7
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

/-! ## 7. Stage `(BND)`: the all-boundary-lag test -/

/-- The integer numerator of the inverse-channel score `M5R a y = mInt a y / 56`. -/
def mInt (a y : DNA) : ℤ := if a = y then 59 else -1

theorem mInt_val (a y : DNA) : M5R a y = (mInt a y : ℝ) / 56 := by
  unfold M5R mInt
  split <;> norm_num

/-- The integer numerator of the boundary score `xi = xiInt / 3136`. -/
def xiInt {L : ℕ} (hL : 0 < L) (Y : DNARead L) (s : Fin (L - 1)) (a b : DNA) : ℤ :=
  mInt a (Y ⟨0, hL⟩) * mInt b (Y ⟨L - (s.val + 1), by have := s.isLt; omega⟩)

theorem xiInt_val {L : ℕ} (hL : 0 < L) (Y : DNARead L) (s : Fin (L - 1)) (a b : DNA) :
    xi hL Y s a b = (xiInt hL Y s a b : ℝ) / 3136 := by
  unfold xi xiInt
  rw [mInt_val, mInt_val]
  push_cast
  ring

/-- Total integer boundary score over the reads. -/
def xiSum {L n : ℕ} (hL : 0 < L) (r : Fin n → DNARead L) (s : Fin (L - 1))
    (a b : DNA) : ℤ :=
  ∑ i : Fin n, xiInt hL (r i) s a b

theorem xibar_eq {L n : ℕ} (hL : 0 < L) (r : Fin n → DNARead L) (s : Fin (L - 1))
    (a b : DNA) :
    xibar hL r s a b = (xiSum hL r s a b : ℝ) / (3136 * (n : ℝ)) := by
  unfold xibar xiSum
  simp_rw [xiInt_val hL]
  rw [Finset.mul_sum]
  push_cast
  rw [Finset.sum_div]
  ring

/-- The cyclic lag count of the candidate: `lagRead hL g t aa bb = lagCount / L`. -/
def lagCount {L : ℕ} (hL : 0 < L) (g : DNARead L) (t : ℕ) (aa bb : DNA) : ℕ :=
  (Finset.univ.filter (fun i : Fin L =>
    g i = aa ∧ g (cycIdx L hL (i.val + t)) = bb)).card

theorem lagRead_eq {L : ℕ} (hL : 0 < L) (g : DNARead L) (t : ℕ) (aa bb : DNA) :
    lagRead hL g t aa bb = (lagCount hL g t aa bb : ℝ) / (L : ℝ) := rfl

/-- The exact fractional form of `xibar - lagRead`. -/
def bndDiff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) (s : Fin (L - 1)) (a b : DNA) : Frac where
  num := (L : ℤ) * xiSum hL r s a b - 3136 * (n : ℤ) * (lagCount hL g (s.val + 1) b a : ℤ)
  den := 3136 * n * L
  den_pos := Nat.mul_pos (Nat.mul_pos (by decide) hn) hL

theorem bndDiff_val {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) (s : Fin (L - 1)) (a b : DNA) :
    (bndDiff hn hL g r s a b).val =
      xibar hL r s a b - lagRead hL g (s.val + 1) b a := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  unfold Frac.val bndDiff
  rw [xibar_eq, lagRead_eq]
  push_cast
  field_simp

/-- The exact fractional form of `tau_B^2 = 64 (u + 4 + ceil(log2 (16L))) / n`. -/
def tauBSq (L n u : ℕ) (hn : 0 < n) : Frac where
  num := 64 * ((u + 4 + ceilLog2 (16 * L) : ℕ) : ℤ)
  den := n
  den_pos := hn

theorem tauBSq_val {L n u : ℕ} (hn : 0 < n) :
    (tauBSq L n u hn).val = tauB L n u ^ 2 := by
  unfold Frac.val tauBSq
  rw [tauB_sq]
  push_cast
  ring

/-- The exact integer decision of one `(BND)` coordinate. -/
def bndOK {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (s : Fin (L - 1)) (a b : DNA) : Bool :=
  (bndDiff hn hL g r s a b).absLeSqrt (tauBSq L n u hn)

theorem bndOK_iff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (s : Fin (L - 1)) (a b : DNA) :
    bndOK hn hL u g r s a b = true ↔
      |xibar hL r s a b - lagRead hL g (s.val + 1) b a| ≤ tauB L n u := by
  unfold bndOK
  have ht : 0 ≤ (tauBSq L n u hn).val := by
    rw [tauBSq_val hn]
    exact sq_nonneg _
  rw [Frac.absLeSqrt_iff _ _ ht, bndDiff_val hn hL, tauBSq_val hn,
    Real.sqrt_sq (tauB_nonneg L n u)]

/-- The `(BND)` conjunct as an exact integer decision. -/
def bndConjOK {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) : Bool :=
  decide (∀ s : Fin (L - 1), ∀ a b : DNA, bndOK hn hL u g r s a b = true)

theorem bndConjOK_iff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) :
    bndConjOK hn hL u g r = true ↔ BNDconj u hL g r := by
  unfold bndConjOK BNDconj
  rw [decide_eq_true_eq]
  exact forall_congr' (fun s => forall_congr' (fun a => forall_congr' (fun b =>
    bndOK_iff hn hL u g r s a b)))

/-! ## 8. Stage `(Q)`: the median-of-means letter statistic -/

/-- Generic finset form of the centred sum-of-squares identity. -/
theorem sum_sq_sub_mean_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hs : s.card ≠ 0) :
    ∑ i ∈ s, (f i - (1 / (s.card : ℝ)) * ∑ j ∈ s, f j) ^ 2 =
      (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2 / (s.card : ℝ) := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
  set m : ℝ := (1 / (s.card : ℝ)) * ∑ j ∈ s, f j with hm
  have hx : ∀ i : ι, (f i - m) ^ 2 = f i ^ 2 + m * (m - 2 * f i) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hx i), Finset.sum_add_distrib, ← Finset.mul_sum]
  have he : ∑ i ∈ s, (m - 2 * f i) = (s.card : ℝ) * m - 2 * ∑ i ∈ s, f i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [← Finset.mul_sum]
  rw [he, hm]
  field_simp
  ring

/-- Per-group letter sum. -/
def groupLetterSum {L n : ℕ} (r : Fin n → DNARead L) (s : Finset (Fin n)) (a : DNA) : ℕ :=
  ∑ i ∈ s, readCount (r i) a

/-- Per-group squared letter sum. -/
def groupLetterSqSum {L n : ℕ} (r : Fin n → DNARead L) (s : Finset (Fin n)) (a : DNA) : ℕ :=
  ∑ i ∈ s, (readCount (r i) a) ^ 2

theorem groupQhat_eq {L n : ℕ} (r : Fin n → DNARead L) (s : Finset (Fin n))
    (hs : s.card ≠ 0) :
    groupQhat r s =
      ((∑ a : DNA, ((s.card : ℝ) * (groupLetterSqSum r s a : ℝ) -
        (groupLetterSum r s a : ℝ) ^ 2))) / (s.card : ℝ) ^ 2 := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
  unfold groupQhat groupXbar
  rw [Finset.sum_comm]
  have hterm : ∀ a : DNA,
      ∑ i ∈ s, ((readCount (r i) a : ℝ) -
          (1 / (s.card : ℝ)) * ∑ j ∈ s, (readCount (r j) a : ℝ)) ^ 2 =
        ((s.card : ℝ) * (groupLetterSqSum r s a : ℝ) -
          (groupLetterSum r s a : ℝ) ^ 2) / (s.card : ℝ) := by
    intro a
    rw [sum_sq_sub_mean_finset s (fun i => (readCount (r i) a : ℝ)) hs]
    unfold groupLetterSqSum groupLetterSum
    push_cast
    field_simp
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_div]
  field_simp

/-- The exact fractional form of `Qhat_j - 29L/300` for a nonempty group. -/
def groupDiff {L n : ℕ} (r : Fin n → DNARead L) (s : Finset (Fin n))
    (hs : 0 < s.card) : Frac where
  num := 300 * ∑ a : DNA, ((s.card : ℤ) * (groupLetterSqSum r s a : ℤ) -
      (groupLetterSum r s a : ℤ) ^ 2) - 29 * (L : ℤ) * (s.card : ℤ) ^ 2
  den := 300 * s.card ^ 2
  den_pos := Nat.mul_pos (by decide) (Nat.pow_pos hs)

theorem groupDiff_val {L n : ℕ} (r : Fin n → DNARead L) (s : Finset (Fin n))
    (hs : 0 < s.card) :
    (groupDiff r s hs).val = groupQhat r s - 29 * (L : ℝ) / 300 := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs)
  unfold Frac.val groupDiff
  rw [groupQhat_eq r s (Nat.ne_of_gt hs)]
  push_cast
  field_simp

/-- The exact fractional form of `tau_Q^2 = 49 L^2 (u+2) / n`. -/
def tauQSq (L n u : ℕ) (hn : 0 < n) : Frac where
  num := 49 * (L : ℤ) ^ 2 * ((u : ℤ) + 2)
  den := n
  den_pos := hn

theorem tauQSq_val {L n u : ℕ} (hn : 0 < n) :
    (tauQSq L n u hn).val = tauQ L n u ^ 2 := by
  unfold Frac.val tauQSq
  rw [tauQ_sq]
  push_cast
  ring

/-- The exact integer decision of one `(Q)` group: `Qhat_j <= 29L/300 + tau_Q`.
An empty group has `Qhat = 0` and always passes. -/
def groupOK {L n : ℕ} (hn : 0 < n) (u : ℕ) (r : Fin n → DNARead L)
    (j : Fin (GQ u)) : Bool :=
  let s := qGroup n (GQ u) j.val
  if hs : 0 < s.card then (groupDiff r s hs).leSqrt (tauQSq L n u hn) else true

theorem groupOK_iff {L n : ℕ} (hn : 0 < n) (u : ℕ) (r : Fin n → DNARead L)
    (j : Fin (GQ u)) :
    groupOK hn u r j = true ↔
      Qhat u r j ≤ 29 * (L : ℝ) / 300 + tauQ L n u := by
  unfold groupOK
  by_cases hs : 0 < (qGroup n (GQ u) j.val).card
  · rw [dite_eq_left hs]
    have ht : 0 ≤ (tauQSq L n u hn).val := by
      rw [tauQSq_val hn]
      exact sq_nonneg _
    have hdiff : (groupDiff r (qGroup n (GQ u) j.val) hs).val =
        Qhat u r j - 29 * (L : ℝ) / 300 := groupDiff_val r _ hs
    rw [Frac.leSqrt_iff _ _ ht, hdiff, tauQSq_val hn,
      Real.sqrt_sq (tauQ_nonneg L n u)]
    constructor <;> intro h <;> linarith
  · rw [dite_eq_right hs]
    have hcard : (qGroup n (GQ u) j.val).card = 0 := by omega
    have hempty : qGroup n (GQ u) j.val = ∅ := Finset.card_eq_zero.mp hcard
    have hq : Qhat u r j = 0 := by
      unfold Qhat groupQhat
      rw [hempty]
      simp
    rw [hq]
    have hnn : (0 : ℝ) ≤ 29 * (L : ℝ) / 300 + tauQ L n u := by
      have h1 : 0 ≤ tauQ L n u := tauQ_nonneg L n u
      positivity
    exact iff_of_true rfl hnn

/-- The `(Q)` conjunct as an exact integer decision. -/
def qConjOK {L n : ℕ} (hn : 0 < n) (u : ℕ) (r : Fin n → DNARead L) : Bool :=
  decide ((GQ u) / 2 + 1 ≤
    (Finset.univ.filter (fun j : Fin (GQ u) => groupOK hn u r j = true)).card)

theorem qConjOK_iff {L n : ℕ} (hn : 0 < n) (u : ℕ) (r : Fin n → DNARead L) :
    qConjOK hn u r = true ↔ Qconj u r := by
  unfold qConjOK Qconj
  rw [decide_eq_true_eq]
  have hfilter : (Finset.univ.filter (fun j : Fin (GQ u) => groupOK hn u r j = true)) =
      Finset.univ.filter (fun j : Fin (GQ u) =>
        Qhat u r j ≤ 29 * (L : ℝ) / 300 + tauQ L n u) := by
    apply Finset.filter_congr
    intro j _
    exact groupOK_iff hn u r j
  rw [hfilter]

/-! ## 9. Stage 1: primitivity of the candidate (trial division) -/

/-- `g` is `H`-periodic: every letter equals the letter at its residue mod `H`. -/
abbrev repAt {L : ℕ} (g : DNARead L) (H : ℕ) : Prop :=
  ∀ i : Fin L, g i = g ⟨i.val % H, lt_of_le_of_lt (Nat.mod_le i.val H) i.isLt⟩

/-- Boolean `H`-periodicity check over the `L` positions. -/
def repAtB {L : ℕ} (g : DNARead L) (H : ℕ) : Bool :=
  (List.finRange L).all fun i =>
    decide (g i = g ⟨i.val % H, lt_of_le_of_lt (Nat.mod_le i.val H) i.isLt⟩)

theorem repAtB_iff {L : ℕ} (g : DNARead L) (H : ℕ) :
    repAtB g H = true ↔ repAt g H := by
  simp [repAtB, repAt]

/-- Exact trial-division primitivity test: no proper period `H < L` dividing `L`. -/
def primOK {L : ℕ} (g : DNARead L) : Bool :=
  (List.range (L + 1)).all fun H =>
    !(decide (L % H = 0) && decide (H < L) && repAtB g H)

theorem primOK_iff {L : ℕ} (g : DNARead L) :
    primOK g = true ↔ PopulationReduction.IsPrimitive g := by
  have h1 : primOK g = true ↔
      ∀ H : ℕ, H ≤ L → ¬ (L % H = 0 ∧ H < L ∧ repAt g H) := by
    unfold primOK
    rw [List.all_eq_true]
    constructor
    · intro h H hHL hcon
      obtain ⟨hd, hl, hr⟩ := hcon
      have hrB : repAtB g H = true := (repAtB_iff g H).mpr hr
      have hh := h H (List.mem_range.mpr (by omega))
      simp [hd, hl, hrB] at hh
    · intro h H hHmem
      have hHL : H ≤ L := by
        have := List.mem_range.mp hHmem
        omega
      by_cases hd : L % H = 0
      · by_cases hl : H < L
        · by_cases hrB : repAtB g H = true
          · exact absurd ⟨hd, hl, (repAtB_iff g H).mp hrB⟩ (h H hHL)
          · simp [hd, hl, hrB]
        · simp [hd, hl]
      · simp [hd]
  rw [h1]
  constructor
  · intro hprim hrep
    obtain ⟨H, hH0, U, q, hq, hlen, hrepU⟩ := hrep
    have hHlt : H < L := by
      have h1 : H < H * q := by
        have hqq : H * q = H + H * (q - 1) := by
          cases q with
          | zero => omega
          | succ q' => simp [Nat.mul_succ]; ring
        rw [hqq]
        have hpos : 0 < H * (q - 1) := Nat.mul_pos hH0 (by omega)
        omega
      omega
    have hdiv : L % H = 0 := by
      rw [← hlen, Nat.mul_mod_right]
    have hrepAt : repAt g H := by
      intro i
      have e1 := hrepU i
      have e2 := hrepU ⟨i.val % H, lt_of_le_of_lt (Nat.mod_le i.val H) i.isLt⟩
      rw [e1, e2]
      congr 1
      apply Fin.ext
      simp
    exact hprim H (le_of_lt hHlt) ⟨hdiv, hHlt, hrepAt⟩
  · intro hprim H hHL hcon
    obtain ⟨hdiv, hHlt, hisrep⟩ := hcon
    have hH1 : 1 ≤ H := Nat.pos_of_ne_zero (fun h0 => by
      subst h0
      simp at hdiv
      omega)
    have hL0 : 0 < L := by omega
    have hdvd : H ∣ L := Nat.dvd_of_mod_eq_zero hdiv
    have hqq : H * (L / H) = L := Nat.mul_div_cancel' hdvd
    have hq1 : 1 < L / H := by
      by_contra hc
      have hc : L / H ≤ 1 := Nat.le_of_not_gt hc
      have hle : L ≤ H := by
        calc L = H * (L / H) := hqq.symm
          _ ≤ H * 1 := Nat.mul_le_mul_left H hc
          _ = H := by ring
      omega
    apply hprim
    exact ⟨H, by omega, fun k => g ⟨k.val, lt_of_lt_of_le k.isLt (le_of_lt hHlt)⟩,
      L / H, hq1, hqq, fun i => hisrep i⟩

/-! ## 10. Stage `(S)`: the concrete small-`L` test `Psi_{L-1}` -/

/-- The integer numerator of `Zsmall`: `Zsmall = zInt / 56^(L-1)`. -/
def zInt {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2) : ℤ :=
  ∏ j : Fin (L - 1), mInt (w j) (Y (linPos hL x j))

theorem zInt_eq {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2) :
    Zsmall w Y hL x = (zInt w Y hL x : ℝ) / (56 : ℝ) ^ (L - 1) := by
  unfold Zsmall zInt
  simp_rw [mInt_val]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rfl

/-- The integer numerator of `Tsmall`: `Tsmall = tInt / (2 * 56^(L-1))`. -/
def tInt {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) : ℤ :=
  zInt w Y hL 0 + zInt w Y hL 1

theorem Tsmall_eq {L : ℕ} (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) :
    Tsmall w Y hL = (tInt w Y hL : ℝ) / (2 * (56 : ℝ) ^ (L - 1)) := by
  unfold Tsmall tInt
  rw [zInt_eq, zInt_eq]
  push_cast
  ring

/-- Total integer small-`L` score over the reads. -/
def fhatInt {L n : ℕ} (w : Kmer L) (r : Fin n → DNARead L) (hL : 2 ≤ L) : ℤ :=
  ∑ i : Fin n, tInt w (r i) hL

theorem fhat_eq {L n : ℕ} (hn : 0 < n) (hL : 2 ≤ L) (w : Kmer L)
    (r : Fin n → DNARead L) :
    fhatSmall hL w r = (fhatInt w r hL : ℝ) / ((n : ℝ) * (2 * (56 : ℝ) ^ (L - 1))) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have h56 : (56 : ℝ) ^ (L - 1) ≠ 0 := by positivity
  unfold fhatSmall fhatInt
  simp_rw [Tsmall_eq]
  rw [← Finset.sum_div]
  push_cast
  field_simp

/-- The exact fractional form of `fhat_w - F_w`. -/
def diffSmall {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (g : DNARead L)
    (w : Kmer L) (r : Fin n → DNARead L) : Frac where
  num := (L : ℤ) * fhatInt w r hL2 -
    (countSmall hL g w : ℤ) * (n : ℤ) * ((2 * 56 ^ (L - 1) : ℕ) : ℤ)
  den := L * n * (2 * 56 ^ (L - 1))
  den_pos := Nat.mul_pos (Nat.mul_pos hL hn)
    (Nat.mul_pos (by decide) (Nat.pow_pos (by norm_num)))

theorem diffSmall_val {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L)
    (g : DNARead L) (w : Kmer L) (r : Fin n → DNARead L) :
    (diffSmall hn hL hL2 g w r).val = fhatSmall hL2 w r - Fsmall hL g w := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  have h56 : ((2 * 56 ^ (L - 1) : ℕ) : ℝ) ≠ 0 := by positivity
  unfold Frac.val diffSmall
  rw [fhat_eq hn hL2]
  unfold Fsmall
  push_cast
  field_simp

/-- The exact fractional form of `tau_w^2 = 10^5 (F_w + 1/L) (u + B_w) / n`. -/
def tauLinSq {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (w : Kmer L) : Frac where
  num := 10 ^ 5 * ((countSmall hL g w : ℤ) + 1) * ((u : ℤ) + (Bsmall hL g w : ℤ))
  den := L * n
  den_pos := Nat.mul_pos hL hn

theorem tauLinSq_val {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (w : Kmer L) :
    (tauLinSq hn hL u g w).val = tauLin hL u n g w ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  unfold Frac.val tauLinSq
  rw [tauLin_sq hL u n g w]
  unfold Fsmall
  push_cast
  field_simp
  ring

/-- The exact integer decision of one linear small-`L` coordinate. -/
def smallOK {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (w : Kmer L) (r : Fin n → DNARead L) : Bool :=
  (diffSmall hn hL hL2 g w r).absLeSqrt (tauLinSq hn hL u g w)

theorem smallOK_iff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (w : Kmer L) (r : Fin n → DNARead L) :
    smallOK hn hL hL2 u g w r = true ↔
      |fhatSmall hL2 w r - Fsmall hL g w| ≤ tauLin hL u n g w := by
  unfold smallOK
  have ht : 0 ≤ (tauLinSq hn hL u g w).val := by
    rw [tauLinSq_val hn hL]
    exact sq_nonneg _
  rw [Frac.absLeSqrt_iff _ _ ht, diffSmall_val hn hL hL2, tauLinSq_val hn hL,
    Real.sqrt_sq (tauLin_nonneg hL u n g w)]

/-- The exact fractional form of the `UMsmall` threshold `256 u / (n L)`. -/
def tauUMsmallSq (L n u : ℕ) (hn : 0 < n) (hL : 0 < L) : Frac where
  num := 256 * (u : ℤ)
  den := n * L
  den_pos := Nat.mul_pos hn hL

theorem tauUMsmallSq_val {L n u : ℕ} (hn : 0 < n) (hL : 0 < L) :
    (tauUMsmallSq L n u hn hL).val = 256 * (u : ℝ) / ((n : ℝ) * (L : ℝ)) := by
  unfold Frac.val tauUMsmallSq
  push_cast
  ring

/-- The exact integer decision of one `UMsmall` letter coordinate (same
difference fraction as `(UM)`, different threshold). -/
def umSmallOK {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) : Bool :=
  (umDiff hn hL g r a).absLeSqrt (tauUMsmallSq L n u hn hL)

theorem umSmallOK_iff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) :
    umSmallOK hn hL u g r a = true ↔
      |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)| ≤
        Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) := by
  unfold umSmallOK
  have ht : 0 ≤ (tauUMsmallSq L n u hn hL).val := by
    rw [tauUMsmallSq_val hn hL]
    positivity
  rw [Frac.absLeSqrt_iff _ _ ht, umDiff_val hn hL, tauUMsmallSq_val hn hL]

/-- The `UMsmall` conjunct as an exact integer decision. -/
def umSmallConjOK {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) : Bool :=
  decide (∀ a : DNA, umSmallOK hn hL u g r a = true)

theorem umSmallConjOK_iff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (u : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) :
    umSmallConjOK hn hL u g r = true ↔ UMsmall u n g r := by
  unfold umSmallConjOK UMsmall
  rw [decide_eq_true_eq]
  exact forall_congr' (fun a => umSmallOK_iff hn hL u g r a)

/-- The linear small-`L` conjunct over the support, as an exact decision. -/
def smallLinOK {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (r : Fin n → DNARead L) : Bool :=
  decide (∀ w ∈ suppSmall hL g, smallOK hn hL hL2 u g w r = true)

theorem smallLinOK_iff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (r : Fin n → DNARead L) :
    smallLinOK hn hL hL2 u g r = true ↔
      ∀ w ∈ suppSmall hL g,
        |fhatSmall hL2 w r - Fsmall hL g w| ≤ tauLin hL u n g w := by
  unfold smallLinOK
  rw [decide_eq_true_eq]
  exact forall_congr' (fun w => forall_congr' (fun _ => smallOK_iff hn hL hL2 u g w r))

/-- The concrete `(S)` conjunct `SconjSmall` as an exact integer decision. -/
def smallConjOK {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (r : Fin n → DNARead L) : Bool :=
  gateSmall L u n && umSmallConjOK hn hL u g r && smallLinOK hn hL hL2 u g r

theorem smallConjOK_iff {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (r : Fin n → DNARead L) :
    smallConjOK hn hL hL2 u g r = true ↔ SconjSmall hL hL2 u n g r := by
  unfold smallConjOK SconjSmall
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, (umSmallConjOK_iff hn hL u g r).mp h2,
      (smallLinOK_iff hn hL hL2 u g r).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, (umSmallConjOK_iff hn hL u g r).mpr h2⟩,
      (smallLinOK_iff hn hL hL2 u g r).mpr h3⟩

/-! ## 11. Assembly: the exact decision of `Psi_U'` -/

/-- The exact integer decision of the whole guard `Psi_U'` with the concrete
small-`L` test at exponent `u + 34` (the instantiation of
`PsiUc_accept_rotate_le_noS`).  Stages are short-circuited; the `(S)` stage
runs only for `L <= 17` and `(UM)`/`(BND)`/`(Q)` only for `18 <= L`. -/
def psiOK {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (r : Fin n → DNARead L) : Bool :=
  gate L u n && primOK g && vConjOK hn (u + 2) g r &&
    (if L ≤ 17 then smallConjOK hn hL hL2 (u + 34) g r else true) &&
    (if 18 ≤ L then umConjOK hn hL u g r && bndConjOK hn hL u g r &&
      qConjOK hn u r else true) &&
    uOK r

theorem psiOK_iff {L n : ℕ} (hn : 2 ≤ n) (hL : 0 < L) (hL2 : 2 ≤ L) (u : ℕ)
    (g : DNARead L) (r : Fin n → DNARead L) :
    psiOK (by omega) hL hL2 u g r = true ↔
      PsiUc u hL (fun r => SconjSmall hL hL2 (u + 34) n g r) g r = true := by
  have hn0 : 0 < n := by omega
  rw [PsiUc_eq_true]
  unfold psiOK otherConj
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨hg, hprim⟩, hv⟩, hs⟩, hbig⟩, hu⟩
    refine ⟨hg, ?_, ⟨?_, ?_, ?_⟩, (uOK_iff hn r).mp hu⟩
    · exact (primitiveOk_eq_true_iff g).mpr ((primOK_iff g).mp hprim)
    · exact (vConjOK_iff hn0 (u + 2) g r).mp hv
    · intro hL17
      rw [ite_eq_left hL17] at hs
      exact (smallConjOK_iff hn0 hL hL2 (u + 34) g r).mp hs
    · intro h18
      rw [ite_eq_left h18] at hbig
      simp only [Bool.and_eq_true] at hbig
      obtain ⟨⟨hum, hbnd⟩, hq⟩ := hbig
      exact ⟨(umConjOK_iff hn0 hL u g r).mp hum,
        (bndConjOK_iff hn0 hL u g r).mp hbnd, (qConjOK_iff hn0 u r).mp hq⟩
  · rintro ⟨hg, hprim, ⟨hv, hs, hbig⟩, hu⟩
    refine ⟨⟨⟨⟨⟨hg, ?_⟩, ?_⟩, ?_⟩, ?_⟩, (uOK_iff hn r).mpr hu⟩
    · exact (primOK_iff g).mpr ((primitiveOk_eq_true_iff g).mp hprim)
    · exact (vConjOK_iff hn0 (u + 2) g r).mpr hv
    · by_cases hL17 : L ≤ 17
      · rw [ite_eq_left hL17]
        exact (smallConjOK_iff hn0 hL hL2 (u + 34) g r).mpr (hs hL17)
      · rw [ite_eq_right hL17]
    · by_cases h18 : 18 ≤ L
      · rw [ite_eq_left h18]
        obtain ⟨hum, hbnd, hq⟩ := hbig h18
        simp only [Bool.and_eq_true]
        exact ⟨⟨(umConjOK_iff hn0 hL u g r).mpr hum,
          (bndConjOK_iff hn0 hL u g r).mpr hbnd⟩, (qConjOK_iff hn0 u r).mpr hq⟩
      · rw [ite_eq_right h18]

end

end AssemblyP1.Noisy5BLGuardExact
