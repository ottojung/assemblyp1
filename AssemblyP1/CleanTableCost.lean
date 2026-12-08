import AssemblyP1.CleanLogPrecision
import AssemblyP1.CleanLinearRuntime

/-!
# Log-table word size and work cost (Milestone 1, #506)

Source: `docs/research/clean-linear-all-lengths-506.md` §2. Clean model only.
This module audits the *actual* integer log table of `CleanLogPrecision`
against the abstract cost model of `CleanLinearRuntime`:

* normalization work: `logInt` finds `k = log₂ j`, `p = 2^k` and calls the
  atanh loop twice with `M = 4b` terms; each term is O(1) bounded-word
  operations, so one entry costs `entryWork H = 64 * bits H`;
* per-entry value bounds by induction (`termsFixed_le`,
  `logSeriesFixed_le`, `ratioFixed_le`, `logInt_le`, `logTable_le`);
* word size: `logTable H j < 2^(7 * bits H)`, and for `H ≤ n+L+2`
  (`n ≥ 1`, `L ≥ 2`) we have `bits H ≤ log₂(nL+L+2) + 8`, so every table
  value and the scale fit in constantly many `W`-bit words;
* shared precomputation: one table for `Hmax = max A B` covers every
  `j ≤ max 2 A` and `j ≤ max 2 B`, and costs no more than building both
  tables separately;
* budget linkage: with the explicit constant `C₁ = 512` the abstract
  `nearLogTableCost` / `largeLogTableCost` dominate the concrete build
  work on the main branch.

The series-term rounding model itself (`≤ 1 unit per division`) is
`CleanLinearLog.nat_div_floor_error`; the analytic tail is
`CleanLinearLog.tail_le_half_pow`. The remaining loop-invariant bridge is
gap G2, documented in `CleanLinearRuntime`.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanTableCost

open Finset CleanLogPrecision CleanLinearRuntime CleanLogLoop CleanIntegerLog
open scoped BigOperators

/-! ## Work model: normalization plus two atanh loops -/

/-- Work per table entry: two `ratioFixed` calls with `M = 4b` terms at
O(8) bounded-word operations per term (`*`, `/`, `+` for the power step and
the series step). -/
def entryWork (H : ℕ) : ℕ := 64 * bits H

/-- Work to build the whole table once: one entry per `j ∈ [1, H]`. -/
def tableBuildWork (H : ℕ) : ℕ := H * entryWork H

theorem bits_mono {A B : ℕ} (h : A ≤ B) : bits A ≤ bits B := by
  unfold bits
  have hmax : max 2 A ≤ max 2 B := by omega
  have hlog : Nat.log2 (max 2 A) ≤ Nat.log2 (max 2 B) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hmax
  omega

theorem tableBuild_mono {A B : ℕ} (h : A ≤ B) :
    tableBuildWork A ≤ tableBuildWork B := by
  unfold tableBuildWork entryWork
  exact Nat.mul_le_mul h (by have := bits_mono h; omega)

/-- Building once for `max A B` costs no more than building both tables. -/
theorem tableBuild_shared (A B : ℕ) :
    tableBuildWork (max A B) ≤ tableBuildWork A + tableBuildWork B := by
  rcases le_total A B with h | h
  · rw [max_eq_right h]
    exact Nat.le_add_left _ _
  · rw [max_eq_left h]
    exact Nat.le_add_right _ _

/-- One table covers every index needed by both generators. -/
theorem shared_table_covers {A Hmax j : ℕ} (hA : A ≤ Hmax)
    (hj : j ≤ max 2 A) : j ≤ max 2 Hmax := by
  exact le_trans hj (by omega)

/-! ## Per-entry value bounds by induction -/

theorem termsFixed_le (D z q : ℕ) (hz : z ≤ D) (hq : q ≤ D) (k : ℕ) :
    CleanLinearLog.termsFixed D z q k ≤ D := by
  induction k with
  | zero => simpa [CleanLinearLog.termsFixed] using hz
  | succ k ih =>
    show CleanLinearLog.termsFixed D z q k * q / D ≤ D
    by_cases hD : D = 0
    · subst hD
      simp [Nat.le_zero.mp hz, Nat.le_zero.mp hq]
    · have hle : CleanLinearLog.termsFixed D z q k * q ≤ D * D :=
        Nat.mul_le_mul ih hq
      have h1 : CleanLinearLog.termsFixed D z q k * q / D ≤ D * D / D :=
        Nat.div_le_div_right hle
      rw [Nat.mul_div_cancel_left _ (by omega : 0 < D)] at h1
      exact h1

theorem logSeriesFixed_le (D z q M : ℕ) (hz : z ≤ D) (hq : q ≤ D) :
    CleanLinearLog.logSeriesFixed D z q M ≤ 2 * D * M := by
  have hterm : ∀ k ∈ range M,
      2 * CleanLinearLog.termsFixed D z q k / (2 * k + 1) ≤ 2 * D := by
    intro k _
    have ht := termsFixed_le D z q hz hq k
    calc 2 * CleanLinearLog.termsFixed D z q k / (2 * k + 1)
        ≤ 2 * CleanLinearLog.termsFixed D z q k := Nat.div_le_self _ _
      _ ≤ 2 * D := Nat.mul_le_mul_left _ ht
  have hsum := Finset.sum_le_card_nsmul (range M)
    (fun k => 2 * CleanLinearLog.termsFixed D z q k / (2 * k + 1)) (2 * D) hterm
  rw [card_range, nsmul_eq_mul, Nat.mul_comm] at hsum
  exact hsum

theorem div_normalized_le (D a b : ℕ) : D * a / (a + 2 * b) ≤ D := by
  by_cases h0 : a + 2 * b = 0
  · have ha0 : a = 0 := by omega
    simp [ha0]
  · have hle : D * a ≤ D * (a + 2 * b) := Nat.mul_le_mul_left _ (by omega)
    have h1 : D * a / (a + 2 * b) ≤ D * (a + 2 * b) / (a + 2 * b) :=
      Nat.div_le_div_right hle
    have h2 : D * (a + 2 * b) / (a + 2 * b) = D := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_cancel_left _ (by omega)
    linarith

theorem sq_normalized_le (a b : ℕ) : a ^ 2 ≤ (a + 2 * b) ^ 2 := by
  have h := mul_self_le_mul_self (Nat.zero_le a) (show a ≤ a + 2 * b by omega)
  simpa [pow_two] using h

theorem div_sq_normalized_le (D a b : ℕ) :
    D * a ^ 2 / (a + 2 * b) ^ 2 ≤ D := by
  by_cases h0 : (a + 2 * b) ^ 2 = 0
  · have hbase : a + 2 * b = 0 := by
      by_contra hne
      have hpos : 0 < (a + 2 * b) ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hne)
      omega
    have ha0 : a = 0 := by omega
    simp [ha0]
  · have hle : D * a ^ 2 ≤ D * (a + 2 * b) ^ 2 :=
      Nat.mul_le_mul_left _ (sq_normalized_le a b)
    have h1 : D * a ^ 2 / (a + 2 * b) ^ 2
        ≤ D * (a + 2 * b) ^ 2 / (a + 2 * b) ^ 2 :=
      Nat.div_le_div_right hle
    have h2 : D * (a + 2 * b) ^ 2 / (a + 2 * b) ^ 2 = D := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_cancel_left _ (by omega)
    linarith

theorem ratioFixed_le (D M a b : ℕ) (_hab : a ≤ b) :
    ratioFixed D M a b ≤ 2 * D * M := by
  unfold ratioFixed
  rw [seriesPair_spec]
  exact logSeriesFixed_le D _ _ M
    (div_normalized_le D a b) (div_sq_normalized_le D a b)

theorem logInt_le (D M j : ℕ) (hj : 1 ≤ j) (_hab : j ≤ 2 * 2 ^ Nat.log2 j) :
    logInt D M j ≤ 2 * D * M * (Nat.log2 j + 1) := by
  have hp1 : 1 ≤ 2 ^ Nat.log2 j := Nat.one_le_two_pow
  have h1 := ratioFixed_le D M 1 1 (by omega)
  have h2 := ratioFixed_le D M (j - 2 ^ Nat.log2 j) (2 ^ Nat.log2 j) (by omega)
  show Nat.log2 j * ratioFixed D M 1 1 + ratioFixed D M (j - 2 ^ Nat.log2 j) (2 ^ Nat.log2 j)
    ≤ 2 * D * M * (Nat.log2 j + 1)
  calc Nat.log2 j * ratioFixed D M 1 1 + ratioFixed D M (j - 2 ^ Nat.log2 j) (2 ^ Nat.log2 j)
      ≤ Nat.log2 j * (2 * D * M) + 2 * D * M :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
    _ = 2 * D * M * (Nat.log2 j + 1) := by ring

theorem logTable_le (H j : ℕ) (hj : 1 ≤ j) (hjH : j ≤ max 2 H) :
    logTable H j ≤ 8 * scaleInt H * (bits H) ^ 2 := by
  have hk : Nat.log2 j + 1 ≤ bits H := by
    have hm : Nat.log2 j ≤ Nat.log2 (max 2 H) :=
      (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le (by omega : j ≠ 0)).trans hjH)
    unfold bits
    omega
  have hjp : j ≤ 2 * 2 ^ Nat.log2 j := by
    have h := Nat.lt_log2_self (n := j)
    omega
  have hle := logInt_le (scaleInt H) (4 * bits H) j hj hjp
  show logInt (scaleInt H) (4 * bits H) j ≤ _
  calc logInt (scaleInt H) (4 * bits H) j
      ≤ 2 * scaleInt H * (4 * bits H) * (Nat.log2 j + 1) := hle
    _ ≤ 2 * scaleInt H * (4 * bits H) * bits H :=
        Nat.mul_le_mul_left _ hk
    _ = 8 * scaleInt H * (bits H) ^ 2 := by ring

/-! ## Word size: every table value fits in constantly many `W`-bit words -/

theorem logTable_lt_pow (H j : ℕ) (hj : 1 ≤ j) (hjH : j ≤ max 2 H) :
    logTable H j < 2 ^ (7 * bits H) := by
  have hb3 : 3 ≤ bits H := by unfold bits; omega
  have hle := logTable_le H j hj hjH
  have hsq : (bits H) ^ 2 < 2 ^ (2 * bits H) := by
    have h1 : bits H < 2 ^ bits H := Nat.lt_two_pow_self
    have h2 : bits H * bits H < 2 ^ bits H * 2 ^ bits H := by gcongr
    rw [← pow_add] at h2
    have he : bits H + bits H = 2 * bits H := by omega
    rw [he] at h2
    have heq : (bits H) ^ 2 = bits H * bits H := by ring
    linarith
  have hD : scaleInt H = 2 ^ (4 * bits H) := rfl
  have hposD : 0 < 8 * scaleInt H := by rw [hD]; positivity
  have hstep : 8 * scaleInt H * (bits H) ^ 2
      < 8 * scaleInt H * 2 ^ (2 * bits H) :=
    Nat.mul_lt_mul_of_pos_left hsq hposD
  have eexp : (3 + 4 * bits H) + 2 * bits H = 6 * bits H + 3 := by omega
  have heq : 8 * scaleInt H * 2 ^ (2 * bits H) = 2 ^ (6 * bits H + 3) := by
    rw [hD, show (8:ℕ) = 2 ^ 3 by norm_num, ← pow_add, ← pow_add, eexp]
  have hfin : (2:ℕ) ^ (6 * bits H + 3) ≤ 2 ^ (7 * bits H) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  linarith

theorem bits_le_word (n L H : ℕ) (hn : 1 ≤ n) (hL : 2 ≤ L) (hH : H ≤ n + L + 2) :
    bits H ≤ Nat.log 2 (n * L + L + 2) + 8 := by
  have h2 : max 2 H ≤ n + L + 2 := by omega
  have hlog : Nat.log2 (max 2 H) ≤ Nat.log 2 (n * L + L + 2) := by
    rw [Nat.log2_eq_log_two]
    apply Nat.log_mono_right
    calc max 2 H ≤ n + L + 2 := h2
      _ ≤ n * L + L + 2 := by
        have : n ≤ n * L := by nlinarith
        omega
  unfold bits
  omega

theorem table_words_fit (n L H j : ℕ) (hn : 1 ≤ n) (hL : 2 ≤ L)
    (hH : H ≤ n + L + 2) (hj : 1 ≤ j) (hjH : j ≤ max 2 H) :
    logTable H j < 2 ^ (7 * (Nat.log 2 (n * L + L + 2) + 8)) ∧
      scaleInt H < 2 ^ (7 * (Nat.log 2 (n * L + L + 2) + 8)) := by
  have hb := bits_le_word n L H hn hL hH
  have h1 := logTable_lt_pow H j hj hjH
  have h2 : 7 * bits H ≤ 7 * (Nat.log 2 (n * L + L + 2) + 8) :=
    Nat.mul_le_mul_left _ hb
  constructor
  · exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
  · have hD : scaleInt H = 2 ^ (4 * bits H) := rfl
    rw [hD]
    have h3 : 4 * bits H < 7 * (Nat.log 2 (n * L + L + 2) + 8) := by omega
    exact Nat.pow_lt_pow_right (by omega) h3

/-! ## Budget linkage: the abstract `C₁` dominates the concrete build -/

theorem bits_le_8_mul (n L H : ℕ) (hH : H ≤ n + L + 2) :
    bits H ≤ 8 * (Nat.log 2 (n + L + 2) + 1) := by
  have h2 : max 2 H ≤ n + L + 2 := by omega
  have hlog : Nat.log2 (max 2 H) ≤ Nat.log 2 (n + L + 2) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_mono_right h2
  unfold bits
  omega

theorem concrete_near_le_abstract (n L : ℕ) (hH : 3 * L / 2 ≤ n + L + 2) :
    tableBuildWork (3 * L / 2) ≤ nearLogTableCost L n 512 := by
  unfold tableBuildWork entryWork nearLogTableCost
  have hb := bits_le_8_mul n L (3 * L / 2) hH
  calc 3 * L / 2 * (64 * bits (3 * L / 2))
      ≤ 3 * L / 2 * (64 * (8 * (Nat.log 2 (n + L + 2) + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
    _ = 3 * L / 2 * (512 * (Nat.log 2 (n + L + 2) + 1)) := by ring_nf

theorem concrete_large_le_abstract (n L hmax : ℕ) (hH : hmax ≤ n + L + 2) :
    tableBuildWork hmax ≤ largeLogTableCost hmax n L 512 := by
  unfold tableBuildWork entryWork largeLogTableCost
  have hb := bits_le_8_mul n L hmax hH
  calc hmax * (64 * bits hmax)
      ≤ hmax * (64 * (8 * (Nat.log 2 (n + L + 2) + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
    _ = hmax * (512 * (Nat.log 2 (n + L + 2) + 1)) := by ring_nf

#print axioms bits_mono
#print axioms tableBuild_shared
#print axioms shared_table_covers
#print axioms termsFixed_le
#print axioms logSeriesFixed_le
#print axioms ratioFixed_le
#print axioms logInt_le
#print axioms logTable_le
#print axioms logTable_lt_pow
#print axioms table_words_fit
#print axioms bits_le_8_mul
#print axioms concrete_near_le_abstract
#print axioms concrete_large_le_abstract

end AssemblyP1.CleanTableCost
