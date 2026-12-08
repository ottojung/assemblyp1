import AssemblyP1.CleanCandidateFilter
import AssemblyP1.CleanLargeGuarded
import AssemblyP1.CleanLargeGenerator

/-! Exact integer arithmetic for the clean large generator / frequency filter.

The mathematical proofs use real empirical frequencies `x w = c w / n`,
`minimum`, `round` and the interval `[0.9/m, 1.1/m]`. The implementation must
use only integer arithmetic. This module gives the corresponding integer
operations and proves they compute exactly the same quantities:

* `roundDiv A n = (2A+n)/(2n)` equals `round (A/n)` (ties towards `+∞`);
* `minPositiveCount` equals the real `minimum` of the empirical law;
* `lengthInterval` is the cross-multiplied form of the length interval;
* `lengthCap n c = 11n/(10c)` is the floor of `1.1/m`, with the length bounds.

No arbitrary real oracle is used: every decision is `Nat` division,
multiplication and comparison.
-/

namespace AssemblyP1.CleanIntegerArithmetic

open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery CleanAllLengthsStructure CleanGenomeFilter
open CleanCandidateFilter CleanLargeGenerator CleanLargeGuarded
open scoped Classical BigOperators

/-! ## Nearest-round division -/

/-- Integer nearest-round of `A/n`, ties towards `+∞`. -/
def roundDiv (A n : ℕ) : ℕ := (2 * A + n) / (2 * n)

theorem roundDiv_eq_round (A n : ℕ) (hn : 0 < n) :
    ((round ((A : ℝ) / (n : ℝ))).toNat) = roundDiv A n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : round ((A : ℝ) / (n : ℝ)) = (roundDiv A n : ℤ) := by
    rw [round_eq_iff, Set.mem_Ico]
    push_cast
    have h1 : (roundDiv A n) * (2 * n) ≤ 2 * A + n := Nat.div_mul_le_self _ _
    have h2 : 2 * A + n < (roundDiv A n + 1) * (2 * n) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * n)).mp (Nat.lt_succ_self _)
    have he : ((2 * A + n : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = (A : ℝ) / (n : ℝ) + 1 / 2 := by
      push_cast
      field_simp
    constructor
    · have h1' : ((roundDiv A n : ℕ) : ℝ) ≤
          ((2 * A + n : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast h1
      rw [he] at h1'
      linarith
    · have h2' : ((2 * A + n : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) <
          (roundDiv A n : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        have h2'' : ((2 * A + n : ℕ) : ℝ) < (((roundDiv A n + 1) * (2 * n) : ℕ) : ℝ) := by
          exact_mod_cast h2
        push_cast at h2'' ⊢
        nlinarith
      rw [he] at h2'
      linarith
  rw [hz]
  exact Int.toNat_natCast _

/-! ## Frequency filter: the minimum of an integer histogram -/

/-- Least positive-count entry of a histogram on a finite support. -/
def minPositiveCount {L : ℕ} (E : Finset (DNARead L)) (c : DNARead L → ℕ) : ℕ :=
  if h : E.Nonempty then (E.image c).min' (h.image c) else 0

/-- The real `minimum` of the empirical law is the least count divided by the
sample size. -/
theorem minimum_freq_eq {L : ℕ} (E : Finset (DNARead L)) (c : DNARead L → ℕ)
    (n : ℕ) (hn : 0 < n) (hE : E.Nonempty) :
    minimum E (fun w => (c w : ℝ) / (n : ℝ)) =
      ((minPositiveCount E c : ℕ) : ℝ) / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold minimum
  rw [dite_eq_left hE]
  unfold minPositiveCount
  rw [dite_eq_left hE]
  set m := (E.image c).min' (hE.image c) with hm_def
  have hm : m ∈ E.image c := Finset.min'_mem _ _
  have hlow : ∀ w ∈ E, m ≤ c w := fun w hw =>
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
  apply le_antisymm
  · apply Finset.min'_le
    obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨w, hw, by rw [hw_eq]⟩
  · apply Finset.le_min'
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlow w hw) hnR.le

/-! ## Length interval by cross multiplication -/

/-- Cross-multiplied length interval for `h` when `m = c/n`. -/
def lengthInterval (n h c : ℕ) : Prop :=
  9 * n ≤ 10 * h * c ∧ 10 * h * c ≤ 11 * n

theorem lengthInterval_iff (n h c : ℕ) (hn : 0 < n) (hc : 0 < c) :
    lengthInterval n h c ↔
      (0.9 : ℝ) / ((c : ℝ) / (n : ℝ)) ≤ (h : ℝ) ∧
        (h : ℝ) ≤ (1.1 : ℝ) / ((c : ℝ) / (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hm : (0 : ℝ) < (c : ℝ) / (n : ℝ) := div_pos hcR hnR
  unfold lengthInterval
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (9 : ℝ) * n ≤ 10 * (h : ℝ) * (c : ℝ) := by exact_mod_cast h1
    have h2' : (10 : ℝ) * (h : ℝ) * (c : ℝ) ≤ 11 * n := by exact_mod_cast h2
    constructor
    · rw [show (0.9 : ℝ) = 9 / 10 by norm_num, div_le_iff₀ hm]
      field_simp
      nlinarith
    · rw [show (1.1 : ℝ) = 11 / 10 by norm_num, le_div_iff₀ hm]
      field_simp
      nlinarith
  · rintro ⟨h1, h2⟩
    have h1' := (div_le_iff₀ hm).mp (by
      simpa only [show (0.9 : ℝ) = 9 / 10 by norm_num] using h1)
    have h2' := (le_div_iff₀ hm).mp (by
      simpa only [show (1.1 : ℝ) = 11 / 10 by norm_num] using h2)
    constructor
    · have : (9 : ℝ) * n ≤ 10 * (h : ℝ) * (c : ℝ) := by
        field_simp at h1' ⊢
        nlinarith
      exact_mod_cast this
    · have : (10 : ℝ) * (h : ℝ) * (c : ℝ) ≤ 11 * n := by
        field_simp at h2' ⊢
        nlinarith
      exact_mod_cast this

/-! ## Length cap -/

/-- Integer cap `⌊1.1/m⌋` for `m = c/n`. -/
def lengthCap (n c : ℕ) : ℕ := (11 * n) / (10 * c)

theorem lengthCap_eq_floor (n c : ℕ) (hn : 0 < n) (hc : 0 < c) :
    lengthCap n c = ⌊(1.1 : ℝ) / ((c : ℝ) / (n : ℝ))⌋₊ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hm : (0 : ℝ) < (c : ℝ) / (n : ℝ) := div_pos hcR hnR
  have hq : (0 : ℝ) ≤ (1.1 : ℝ) / ((c : ℝ) / (n : ℝ)) := by positivity
  rw [eq_comm, Nat.floor_eq_iff hq]
  have h1 : lengthCap n c * (10 * c) ≤ 11 * n := Nat.div_mul_le_self _ _
  have h2 : 11 * n < (lengthCap n c + 1) * (10 * c) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 10 * c)).mp (Nat.lt_succ_self _)
  constructor
  · rw [show (1.1 : ℝ) = 11 / 10 by norm_num, le_div_iff₀ hm]
    have h1' : (lengthCap n c : ℝ) * (10 * (c : ℝ)) ≤ 11 * (n : ℝ) := by
      exact_mod_cast h1
    field_simp
    nlinarith
  · rw [show (1.1 : ℝ) = 11 / 10 by norm_num, div_lt_iff₀ hm]
    have h2' : 11 * (n : ℝ) < ((lengthCap n c : ℝ) + 1) * (10 * (c : ℝ)) := by
      exact_mod_cast h2
    field_simp
    nlinarith

/-- The cap lies between the true length and twice it, from the integer
forms of `0.99 ≤ m G` and `m G ≤ 1.01`. -/
theorem lengthCap_bounds (G n c : ℕ) (_hn : 0 < n) (hc : 0 < c)
    (hlo : 99 * n ≤ 100 * c * G) (hhi : 100 * c * G ≤ 101 * n) :
    G ≤ lengthCap n c ∧ lengthCap n c ≤ 2 * G := by
  have hcap : lengthCap n c = (11 * n) / (10 * c) := rfl
  have hlo' : (99 : ℝ) * n ≤ 100 * c * G := by exact_mod_cast hlo
  have hhi' : (100 : ℝ) * c * G ≤ 101 * n := by exact_mod_cast hhi
  constructor
  · rw [hcap, Nat.le_div_iff_mul_le (by omega : 0 < 10 * c)]
    have : (G : ℝ) * (10 * c) ≤ 11 * n := by nlinarith
    exact_mod_cast this
  · rw [hcap, Nat.div_le_iff_le_mul (by omega : 0 < 10 * c)]
    have hstrong : (11 : ℝ) * n ≤ 2 * G * (10 * c) := by nlinarith
    have hstrongN : 11 * n ≤ 2 * G * (10 * c) := by exact_mod_cast hstrong
    omega

/-! ## Links to the generator and the guarded length inference -/

/-- Rounded counts of the large generator, computed from an integer
histogram `obs` of `n` reads. -/
theorem counts_eq_roundDiv (L h n : ℕ) (E : Finset (DNARead L))
    (rep : RepMap L) (obs : DNARead L → ℕ) (x : DNARead L → ℝ)
    (hx : ∀ w, x w = (obs w : ℝ) / (n : ℝ)) (hn : 0 < n) (w : DNARead L) :
    counts L h E rep x w =
      if w ∈ E then roundDiv (h * obs (rep E w)) n else 0 := by
  unfold counts
  by_cases hw : w ∈ E
  · rw [ite_eq_left hw, ite_eq_left hw]
    have harg : (h : ℝ) * x (rep E w) = ((h * obs (rep E w) : ℕ) : ℝ) / (n : ℝ) := by
      rw [hx]
      push_cast
      ring
    rw [harg, roundDiv_eq_round _ _ hn]
  · rw [ite_eq_right hw, ite_eq_right hw]

/-- The guarded inferred maximum is the integer cap of the least
representative count. -/
theorem inferredMax_eq_lengthCap (L : ℕ) (E : Finset (DNARead L))
    (R : RepFamily L) (c : DNARead L → ℕ) (x : DNARead L → ℝ) (n : ℕ)
    (hn : 0 < n) (hR : (R E).Nonempty) (hpos : ∀ w ∈ R E, 0 < c w)
    (hx : ∀ w, x w = (c w : ℝ) / (n : ℝ)) :
    inferredMax L E R x = lengthCap n (minPositiveCount (R E) c) := by
  have hm : minPositiveCount (R E) c ≠ 0 := by
    unfold minPositiveCount
    rw [dite_eq_left hR]
    have hmem : ((R E).image c).min' (hR.image c) ∈ (R E).image c := Finset.min'_mem _ _
    obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hmem
    have hp : 0 < ((R E).image c).min' (hR.image c) := by
      have h1 := hpos w hw
      omega
    exact hp.ne'
  have hmn : 0 < minPositiveCount (R E) c := Nat.pos_of_ne_zero hm
  unfold inferredMax
  have hxfun : x = fun w => (c w : ℝ) / (n : ℝ) := funext hx
  rw [hxfun, minimum_freq_eq (R E) c n hn hR]
  exact (lengthCap_eq_floor n _ hn hmn).symm

#print axioms roundDiv_eq_round
#print axioms minimum_freq_eq
#print axioms lengthInterval_iff
#print axioms lengthCap_eq_floor
#print axioms lengthCap_bounds
#print axioms counts_eq_roundDiv
#print axioms inferredMax_eq_lengthCap

end AssemblyP1.CleanIntegerArithmetic
