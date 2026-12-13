import AssemblyP1.Noisy5BLStatistic
import AssemblyP1.X10K14Inversion

set_option autoImplicit false

/-!
# Exact order-15 channel inversion at `eps = 1/20` (#506 milestone 2)

The 5% symmetric substitution channel on one nucleotide is the `4 x 4`
matrix `K5R a b = 19/20` if `a = b` and `1/60` otherwise
(`AssemblyP1.NoisyReadModel.baseChannel`), with inverse
`M5R a b = 59/56` if `a = b` and `-1/56` otherwise
(`AssemblyP1.Noisy5BLUpperConcentration.M5R`).  On `15`-mers the channel is
the `15`-fold tensor power `KR15`, whose inverse is `MR15`; this module proves
both two-sided inverse identities and packages the resulting pair of
mutually inverse linear maps on count vectors.

`expect_inverse_count` is the expectation identity already available in the
repository for the inverse-channel statistic: for a query `c` at the `15`
consecutive positions, the expected debiased count is `D_15(S)_c / L`
(`Noisy5BLStatistic.expect_T_noisy_self`).  `expected_raw_count` turns it
around with the tensor inverse: the expected raw `15`-mer count vector of a
noisy read at exactly `1/20` is `KR15` applied to `D_15(S)`.
-/

namespace AssemblyP1.X10K14Channel

open Finset
open SourceFaithfulIs ResearchQuestions ResearchPopulation NoisyReadModel
open Noisy5ChannelAlgebra Noisy5BLUpperConcentration Noisy5BLStatistic Noisy5AdjacentLower
open OrientedRigidity X10K14Inversion
open scoped BigOperators

variable {L : ℕ}

/-- The 5% channel over `ℝ`: `19/20` on the diagonal, `1/60` off it. -/
noncomputable def K5R (a b : DNA) : ℝ := if a = b then 19 / 20 else 1 / 60

theorem K5R_eq_baseChannel (a b : DNA) : K5R a b = baseChannel (1 / 20) a b := by
  unfold K5R baseChannel
  norm_num

theorem K5R_symm (a b : DNA) : K5R a b = K5R b a := by
  unfold K5R
  by_cases h : a = b
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem M5R_symm (a b : DNA) : M5R a b = M5R b a := by
  unfold M5R
  by_cases h : a = b
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- `K5R * M5R = I` entrywise. -/
theorem K5R_mul_M5R (a b : DNA) :
    ∑ y : DNA, K5R a y * M5R b y = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K5R, M5R, Fin.sum_univ_succ] <;> norm_num

/-- `M5R * K5R = I` entrywise. -/
theorem M5R_mul_K5R (a b : DNA) :
    ∑ y : DNA, M5R a y * K5R b y = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [K5R, M5R, Fin.sum_univ_succ] <;> norm_num

/-- The `m`-fold tensor power of the 5% channel. -/
noncomputable def tensorKR (m : ℕ) (x y : Fin m → DNA) : ℝ :=
  ∏ i : Fin m, K5R (x i) (y i)

/-- The `m`-fold tensor power of the inverse channel. -/
noncomputable def tensorMR (m : ℕ) (x y : Fin m → DNA) : ℝ :=
  ∏ i : Fin m, M5R (x i) (y i)

theorem tensorMR_symm (m : ℕ) (x y : Fin m → DNA) :
    tensorMR m x y = tensorMR m y x := by
  apply Finset.prod_congr rfl
  intro i _
  exact M5R_symm _ _

theorem tensorKR_symm (m : ℕ) (x y : Fin m → DNA) :
    tensorKR m x y = tensorKR m y x := by
  apply Finset.prod_congr rfl
  intro i _
  exact K5R_symm _ _

/-- `K^{tensor m} * M^{tensor m} = I` entrywise. -/
theorem tensorKR_mul_tensorMR (m : ℕ) (x w : Fin m → DNA) :
    ∑ y : Fin m → DNA, tensorKR m x y * tensorMR m y w = if x = w then 1 else 0 := by
  have hM : ∀ y : Fin m → DNA, tensorMR m y w = ∏ i : Fin m, M5R (w i) (y i) := by
    intro y
    apply Finset.prod_congr rfl
    intro i _
    exact M5R_symm _ _
  calc
    ∑ y : Fin m → DNA, tensorKR m x y * tensorMR m y w
        = ∑ y : Fin m → DNA, ∏ i : Fin m,
            (K5R (x i) (y i) * M5R (w i) (y i)) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [hM y, tensorKR, Finset.prod_mul_distrib]
    _ = ∏ i : Fin m, ∑ a : DNA, K5R (x i) a * M5R (w i) a :=
      sum_product (fun i a => K5R (x i) a * M5R (w i) a)
    _ = ∏ i : Fin m, (if x i = w i then 1 else 0) := by
      apply Finset.prod_congr rfl
      intro i _
      exact K5R_mul_M5R (x i) (w i)
    _ = if x = w then 1 else 0 := by
      by_cases h : x = w
      · subst h
        simp
      · rw [ite_eq_right h]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- `M^{tensor m} * K^{tensor m} = I` entrywise. -/
theorem tensorMR_mul_tensorKR (m : ℕ) (x w : Fin m → DNA) :
    ∑ y : Fin m → DNA, tensorMR m x y * tensorKR m y w = if x = w then 1 else 0 := by
  have h := tensorKR_mul_tensorMR m w x
  have hif : (if x = w then (1 : ℝ) else 0) = (if w = x then 1 else 0) := by
    by_cases h : x = w
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hsum : (∑ y : Fin m → DNA, tensorMR m x y * tensorKR m y w)
      = ∑ y : Fin m → DNA, tensorKR m w y * tensorMR m y x := by
    apply Finset.sum_congr rfl
    intro y _
    rw [tensorKR_symm m w y, tensorMR_symm m y x]
    ring
  rw [hsum, h]
  exact hif.symm

/-- Left multiplication of a count vector by the tensor channel. -/
noncomputable def applyKR (m : ℕ) (p : (Fin m → DNA) → ℝ) : (Fin m → DNA) → ℝ :=
  fun y => ∑ x : Fin m → DNA, p x * tensorKR m x y

/-- Left multiplication of a count vector by the inverse tensor channel. -/
noncomputable def applyMR (m : ℕ) (q : (Fin m → DNA) → ℝ) : (Fin m → DNA) → ℝ :=
  fun y => ∑ x : Fin m → DNA, q x * tensorMR m x y

/-- The explicit inverse of `applyKR`: applying the inverse tensor channel
returns the original vector. -/
theorem applyMR_applyKR (m : ℕ) (p : (Fin m → DNA) → ℝ) :
    applyMR m (applyKR m p) = p := by
  funext w
  unfold applyMR applyKR
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp_rw [tensorKR_mul_tensorMR]
  rw [Finset.sum_eq_single w]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

/-- The other composition: the tensor channel is a left inverse of its
explicit inverse. -/
theorem applyKR_applyMR (m : ℕ) (q : (Fin m → DNA) → ℝ) :
    applyKR m (applyMR m q) = q := by
  funext w
  unfold applyKR applyMR
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp_rw [tensorMR_mul_tensorKR]
  rw [Finset.sum_eq_single w]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

/-! ## The expected raw `15`-mer count vector

The read is a length-`L` circular word, so its cyclic `15`-mer at start `x` is
`readWindow hL Y x`.  The repository already proves the inverse-channel mean
identity `Noisy5BLStatistic.expect_T_noisy_self`; the tensor inverse below
turns it into the raw count vector.
-/

/-- The cyclic `15`-mer of a read at start `x`. -/
def readWindow {L : ℕ} (hL : 0 < L) (Y : Fin L → DNA) (x : Fin L) : Fin 15 → DNA :=
  fun i => Y ⟨(x.val + i.val) % L, Nat.mod_lt _ hL⟩

/-- The raw cyclic `15`-mer count of a read. -/
def rawCount {L : ℕ} (hL : 0 < L) (Y : Fin L → DNA) (c : Fin 15 → DNA) : ℕ :=
  (Finset.univ.filter (fun x : Fin L => readWindow hL Y x = c)).card

theorem rawCount_eq_sum {L : ℕ} (hL : 0 < L) (Y : Fin L → DNA) (c : Fin 15 → DNA) :
    (rawCount hL Y c : ℝ) =
      ∑ x : Fin L, (if readWindow hL Y x = c then (1 : ℝ) else 0) := by
  unfold rawCount
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : readWindow hL Y x = c <;> simp [h]

/-- The consecutive-position query `t i = i`. -/
def consecutive {L : ℕ} (h15 : 15 ≤ L) : Fin 15 → Fin L :=
  fun i => ⟨i.val, by have := i.isLt; omega⟩

theorem consecutive_injective {L : ℕ} (h15 : 15 ≤ L) :
    Function.Injective (consecutive h15 : Fin 15 → Fin L) := by
  intro a b hab
  have hv : (consecutive h15 a).val = (consecutive h15 b).val := congrArg Fin.val hab
  exact Fin.ext hv

/-- The query statistic at consecutive positions is the tensor inverse applied
to the read's `15`-windows. -/
theorem Tstat_consecutive_eq {L : ℕ} (hL : 0 < L) (h15 : 15 ≤ L)
    (c : Fin 15 → DNA) (Y : Fin L → DNA) :
    Tstat c (consecutive h15) Y =
      (1 / (L : ℝ)) * ∑ x : Fin L, tensorMR 15 c (readWindow hL Y x) := by
  simp only [Tstat, tensorMR, readWindow, consecutive]
  congr 1

/-- `Dcount` at consecutive positions is `D_15(S)`. -/
theorem Dcount_consecutive_eq {L : ℕ} (hL : 0 < L) (h15 : 15 ≤ L)
    (S : Fin L → DNA) (c : Fin 15 → DNA) :
    Dcount ⟨L, hL, S⟩ c (consecutive h15) = D hL 15 S c := by
  unfold Dcount D specCount
  congr 1
  apply Finset.filter_congr
  intro x _
  constructor
  · intro h
    funext i
    exact h i
  · intro h i
    exact congrFun h i

/-- The expected inverse-channel statistic at exactly `1/20` is
`D_15(S)_c / L` (the repository's `expect_T_noisy_self`, specialized). -/
theorem expect_inverse_count {L : ℕ} (hL : 0 < L) (h15 : 15 ≤ L)
    (S : Fin L → DNA) (c : Fin 15 → DNA) :
    (∑ Y : DNARead L, noisy5Law ⟨L, hL, S⟩ L Y *
        ((1 / (L : ℝ)) * ∑ x : Fin L, tensorMR 15 c (readWindow hL Y x)))
      = (D hL 15 S c : ℝ) / (L : ℝ) := by
  have h := expect_T_noisy_self (S := ⟨L, hL, S⟩) (c := c)
    (t := consecutive h15) (consecutive_injective h15)
  simp_rw [Tstat_consecutive_eq hL h15, Dcount_consecutive_eq hL h15] at h
  exact h

/-- **The expected raw `15`-mer count vector.**  For a noisy read at exactly
`1/20`, the expected cyclic `15`-mer count vector is the tensor channel
applied to the truth spectrum `D_15(S)`: the `15`-fold tensor power of the
`4 x 4` channel matrix is the explicit invertible linear map, with inverse
`MR15`. -/
theorem expect_raw_count {L : ℕ} (hL : 0 < L) (h15 : 15 ≤ L)
    (S : Fin L → DNA) (a : Fin 15 → DNA) :
    (∑ Y : DNARead L, noisy5Law ⟨L, hL, S⟩ L Y * (rawCount hL Y a : ℝ))
      = ∑ c : Fin 15 → DNA, tensorKR 15 a c * (D hL 15 S c : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLne : ((L : ℝ))⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hLpos)
  set G : DNAGenome := ⟨L, hL, S⟩
  set E : (Fin 15 → DNA) → ℝ :=
    fun c => ∑ Y : DNARead L, noisy5Law G L Y * (rawCount hL Y c : ℝ) with hE
  -- (A) the inverse-channel average identity, solved for the inner sum
  have hA : ∀ y : Fin 15 → DNA,
      (∑ Y : DNARead L, noisy5Law G L Y *
        (∑ x : Fin L, tensorMR 15 y (readWindow hL Y x)))
        = (D hL 15 S y : ℝ) := by
    intro y
    have h := expect_inverse_count hL h15 S y
    have h1 : (∑ Y : DNARead L, noisy5Law G L Y *
          (1 / (L : ℝ) * ∑ x : Fin L, tensorMR 15 y (readWindow hL Y x)))
        = (1 / (L : ℝ)) * ∑ Y : DNARead L, noisy5Law G L Y *
          (∑ x : Fin L, tensorMR 15 y (readWindow hL Y x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Y _
      ring
    have h' : ((L : ℝ))⁻¹ *
        (∑ Y : DNARead L, noisy5Law G L Y *
          (∑ x : Fin L, tensorMR 15 y (readWindow hL Y x)))
        = ((L : ℝ))⁻¹ * (D hL 15 S y : ℝ) := by
      have hh := h
      rw [h1, div_eq_mul_inv] at hh
      rw [one_mul] at hh
      rw [hh]
      ring
    exact mul_left_cancel₀ hLne h' 
  -- (B) the tensor inverse applied to a raw count is the sum of its windows
  have hB : ∀ y : Fin 15 → DNA, ∀ Y : DNARead L,
      (∑ c : Fin 15 → DNA, tensorMR 15 y c * (rawCount hL Y c : ℝ))
        = ∑ x : Fin L, tensorMR 15 y (readWindow hL Y x) := by
    intro y Y
    simp_rw [rawCount_eq_sum hL Y, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (readWindow hL Y x)]
    · rw [ite_eq_left rfl, mul_one]
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb), mul_zero]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  -- (C) the inverse channel of the raw counts is the truth spectrum
  have hC : ∀ y : Fin 15 → DNA,
      (∑ c : Fin 15 → DNA, tensorMR 15 y c * E c) = (D hL 15 S y : ℝ) := by
    intro y
    calc
      (∑ c : Fin 15 → DNA, tensorMR 15 y c * E c)
          = ∑ Y : DNARead L, noisy5Law G L Y *
              (∑ c : Fin 15 → DNA, tensorMR 15 y c * (rawCount hL Y c : ℝ)) := by
            simp only [hE, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro Y _
            apply Finset.sum_congr rfl
            intro c _
            ring
      _ = ∑ Y : DNARead L, noisy5Law G L Y *
              (∑ x : Fin L, tensorMR 15 y (readWindow hL Y x)) := by
            simp_rw [hB y]
      _ = (D hL 15 S y : ℝ) := hA y
  -- (D) apply the channel to both sides
  have hcomp := congrFun (applyKR_applyMR 15 E) a
  have hinner : ∀ y : Fin 15 → DNA, (applyMR 15 E) y = (D hL 15 S y : ℝ) := by
    intro y
    show (∑ x : Fin 15 → DNA, E x * tensorMR 15 x y) = (D hL 15 S y : ℝ)
    rw [show (∑ x : Fin 15 → DNA, E x * tensorMR 15 x y)
        = ∑ x : Fin 15 → DNA, tensorMR 15 y x * E x from by
          apply Finset.sum_congr rfl
          intro x _
          rw [tensorMR_symm 15 y x]
          ring]
    exact hC y
  have hout : E a = ∑ y : Fin 15 → DNA, (D hL 15 S y : ℝ) * tensorKR 15 y a := by
    rw [← hcomp]
    simp only [applyKR]
    simp_rw [hinner]
  change E a = ∑ c : Fin 15 → DNA, tensorKR 15 a c * (D hL 15 S c : ℝ)
  rw [hout]
  apply Finset.sum_congr rfl
  intro y _
  rw [tensorKR_symm 15 a y]
  ring

/-- **The rounding margin.**  If a real number is within `1/2` of an integer,
rounding returns that integer.  This is the margin step of the branch: on the
good event `|L * mean T_c - D_15(S)_c| < 1/2`, the rounded inverted count is
exactly the true count. -/
theorem round_eq_of_abs_lt_half {x : ℝ} {n : ℤ} (h : |x - n| < 1 / 2) :
    round x = n := by
  rw [round_eq_iff, Set.mem_Ico]
  constructor <;> linarith [abs_lt.mp h]

end AssemblyP1.X10K14Channel
