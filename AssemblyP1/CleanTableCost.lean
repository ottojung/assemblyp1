import AssemblyP1.CleanLogPrecision
import AssemblyP1.CleanLinearRuntime
import AssemblyP1.CleanScoreFixed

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

open Finset CleanLogPrecision CleanLinearRuntime CleanLogLoop CleanIntegerLog CleanScoreFixed
open scoped BigOperators

/-! ## Work model: normalization plus two atanh loops -/

/-- Bounded-word operations per fused term of `seriesPair`: one product
`t*q`, two divisions (by `D` and by `2k+1`), one doubling `2*t` and one
addition to the accumulator. -/
def fusedTermOps : ℕ := 5

/-- Work of the fused loop with `M` terms. The loop is fused: the power and
the partial sum are updated in the same pass, so this is `M` iterations. -/
def fusedLoopWork (M : ℕ) : ℕ := M * fusedTermOps

/-- Work per table entry, charged from the actual fused loop: normalization
(`k = log₂ j`, `p = 2^k`, two ratio numerators/denominators: 4 operations)
plus two `ratioFixed` calls with `M = 4b` terms each. -/
def entryWork (H : ℕ) : ℕ := 4 + 2 * fusedLoopWork (4 * bits H)

theorem entryWork_eq (H : ℕ) : entryWork H = 4 + 40 * bits H := by
  unfold entryWork fusedLoopWork fusedTermOps
  ring

theorem entryWork_mono {A B : ℕ} (h : bits A ≤ bits B) : entryWork A ≤ entryWork B := by
  rw [entryWork_eq, entryWork_eq]
  omega

theorem entryWork_le_sixtyfour (H : ℕ) : entryWork H ≤ 64 * bits H := by
  rw [entryWork_eq]
  have hb : 8 ≤ bits H := by unfold bits; omega
  nlinarith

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
  unfold tableBuildWork
  exact Nat.mul_le_mul h (entryWork_mono (bits_mono h))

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
  have hb := bits_le_8_mul n L (3 * L / 2) hH
  have h64 := entryWork_le_sixtyfour (3 * L / 2)
  unfold tableBuildWork nearLogTableCost
  calc 3 * L / 2 * entryWork (3 * L / 2)
      ≤ 3 * L / 2 * (64 * bits (3 * L / 2)) := Nat.mul_le_mul_left _ h64
    _ ≤ 3 * L / 2 * (64 * (8 * (Nat.log 2 (n + L + 2) + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
    _ = 3 * L / 2 * (512 * (Nat.log 2 (n + L + 2) + 1)) := by ring_nf

theorem concrete_large_le_abstract (n L hmax : ℕ) (hH : hmax ≤ n + L + 2) :
    tableBuildWork hmax ≤ largeLogTableCost hmax n L 512 := by
  have hb := bits_le_8_mul n L hmax hH
  have h64 := entryWork_le_sixtyfour hmax
  unfold tableBuildWork largeLogTableCost
  calc hmax * entryWork hmax
      ≤ hmax * (64 * bits hmax) := Nat.mul_le_mul_left _ h64
    _ ≤ hmax * (64 * (8 * (Nat.log 2 (n + L + 2) + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
    _ = hmax * (512 * (Nat.log 2 (n + L + 2) + 1)) := by ring_nf

/-! ## Precision versus cap

`CleanCertifiedScore.intScore` builds the table with precision parameter
`H = n+L` (`logTable (n+L) j`), while the number of entries is bounded by the
near or large cap `Hcap`. These are different roles: precision fixes the
scale, term count and error; the cap only says which indices are queried.
-/

/-- Precision parameter: `n+L` (as in `CleanCertifiedScore`). -/
def precisionParam (n L : ℕ) : ℕ := n + L

/-- Word width in bits at the precision actually used. -/
def wordBits (n L : ℕ) : ℕ := Nat.log 2 (n * L + L + 2) + 8

/-- Capped table lookup: precision from `n+L`; the cap is the caller's. -/
def logTableCapped (n L j : ℕ) : ℕ := logTable (precisionParam n L) j

/-- A capped table entry is within `2^-bits(n+L)` of `log j`, for every
index up to the cap (the cap only needs to be within the precision). -/
theorem logTableCapped_error (n L Hcap j : ℕ) (hj : 0 < j) (hjH : j ≤ max 2 Hcap)
    (hHcap : Hcap ≤ precisionParam n L) :
    |(logTableCapped n L j : ℝ) / scaleInt (precisionParam n L) - Real.log j|
      ≤ (1/2:ℝ) ^ bits (precisionParam n L) := by
  unfold logTableCapped
  exact logTable_error (precisionParam n L) j hj
    (le_trans hjH (max_le_max (le_refl 2) hHcap))

theorem bits_precision_le_word (n L : ℕ) (hn : 1 ≤ n) (hL : 2 ≤ L) :
    bits (precisionParam n L) ≤ wordBits n L := by
  have h := bits_le_word n L (precisionParam n L) hn hL
    (by unfold precisionParam; omega)
  simpa [wordBits] using h

/-- Every table entry the algorithm queries fits in `7·wordBits` bits. -/
theorem capped_entry_fit (n L Hcap j : ℕ) (hn : 1 ≤ n) (hL : 2 ≤ L)
    (hHcap : Hcap ≤ precisionParam n L) (hj : 1 ≤ j) (hjH : j ≤ max 2 Hcap) :
    logTableCapped n L j < 2 ^ (7 * wordBits n L) := by
  have hH : precisionParam n L ≤ n + L + 2 := by unfold precisionParam; omega
  have hj' : j ≤ max 2 (precisionParam n L) :=
    le_trans hjH (max_le_max (le_refl 2) hHcap)
  have h := (table_words_fit n L (precisionParam n L) j hn hL hH hj hj').1
  simpa [logTableCapped, wordBits] using h

/-! ## Intermediate products

The arithmetic inside one table entry uses products of two (or three) table
values: the fused-loop product `t*q` and the initialization numerator
`D*a^2` of the atanh coordinate. `D = scaleInt (n+L)` and every argument
`a ≤ n+L` satisfies `a ≤ 2^bits(n+L)` (from `precision_budget`).
-/

/-- An admissible argument is below one power of the scale:
`a ≤ n+L → a ≤ 2^bits(n+L)` and `scaleInt = (2^bits)^4`. -/
theorem arg_le_pow (n L a : ℕ) (ha : a ≤ precisionParam n L) :
    a ≤ 2 ^ bits (precisionParam n L) := by
  have h := precision_budget (precisionParam n L)
  omega

theorem scaleInt_eq_pow (n L : ℕ) :
    scaleInt (precisionParam n L) = (2 ^ bits (precisionParam n L)) ^ 4 := by
  unfold scaleInt
  rw [show 4 * bits (precisionParam n L) = bits (precisionParam n L) * 4 by ring,
    Nat.pow_mul]

/-- `8·(n+L) ≤ 2^wordBits`, so the signed score's coefficient fits in one word. -/
theorem eight_mul_le_word (n L : ℕ) (hL : 2 ≤ L) :
    8 * (n + L) ≤ 2 ^ wordBits n L := by
  have h1 : n + L ≤ n * L + L + 2 := by nlinarith
  have h2 : 8 * (n * L + L + 2) < 2 ^ (Nat.log 2 (n * L + L + 2) + 4) := by
    have h4 : n * L + L + 2 < 2 ^ (Nat.log 2 (n * L + L + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < 2) _
    have h3 : 8 * (n * L + L + 2) < 8 * 2 ^ (Nat.log 2 (n * L + L + 2) + 1) := by
      nlinarith
    have h5 : (8:ℕ) = 2 ^ 3 := by norm_num
    rw [h5, ← pow_add] at h3
    have he : 3 + (Nat.log 2 (n * L + L + 2) + 1) = Nat.log 2 (n * L + L + 2) + 4 := by
      omega
    rwa [he] at h3
  have h6 : 2 ^ (Nat.log 2 (n * L + L + 2) + 4) ≤ 2 ^ wordBits n L :=
    Nat.pow_le_pow_right (by omega) (by unfold wordBits; omega)
  have h7 : 8 * (n + L) ≤ 8 * (n * L + L + 2) := Nat.mul_le_mul_left 8 h1
  linarith

/-- The fixed-point scale fits in `4·W + 1` bits (at most 5 words). -/
theorem scale_fit (n L : ℕ) (hn : 1 ≤ n) (hL : 2 ≤ L) :
    scaleInt (precisionParam n L) < 2 ^ (4 * wordBits n L + 1) := by
  have hb : bits (precisionParam n L) ≤ wordBits n L := bits_precision_le_word n L hn hL
  have hD : scaleInt (precisionParam n L) = 2 ^ (4 * bits (precisionParam n L)) := rfl
  rw [hD]
  apply Nat.pow_lt_pow_right (by omega)
  omega

/-- The fused-loop product `t*q` fits in `8·W + 1` bits (at most 9 words). -/
theorem loop_product_fit (n L : ℕ) (hn : 1 ≤ n) (hL : 2 ≤ L) :
    scaleInt (precisionParam n L) ^ 2 < 2 ^ (8 * wordBits n L + 1) := by
  have hb : bits (precisionParam n L) ≤ wordBits n L := bits_precision_le_word n L hn hL
  have hD : scaleInt (precisionParam n L) = 2 ^ (4 * bits (precisionParam n L)) := rfl
  rw [hD]
  conv_lhs => rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by omega)
  omega

/-- The initialization numerator `D*a^2` fits in `6·W + 1` bits (at most 7
words), because `a ≤ 2^b` and `D = (2^b)^4`. -/
theorem init_numerator_fit (n L a : ℕ) (hn : 1 ≤ n) (hL : 2 ≤ L)
    (ha : a ≤ precisionParam n L) :
    scaleInt (precisionParam n L) * a ^ 2 < 2 ^ (6 * wordBits n L + 1) := by
  set b := bits (precisionParam n L) with hb
  have hbW : b ≤ wordBits n L := bits_precision_le_word n L hn hL
  have ha' : a ≤ 2 ^ b := arg_le_pow n L a ha
  have hD : scaleInt (precisionParam n L) = 2 ^ (4 * b) := rfl
  have hsq : a ^ 2 ≤ (2 ^ b) ^ 2 := Nat.pow_le_pow_left ha' 2
  have h2 : (2 ^ b) ^ 2 = 2 ^ (2 * b) := by
    conv_lhs => rw [← pow_mul]
    rw [show b * 2 = 2 * b by omega]
  have hprod : scaleInt (precisionParam n L) * a ^ 2 ≤ 2 ^ (6 * b) := by
    rw [hD]
    calc 2 ^ (4 * b) * a ^ 2 ≤ 2 ^ (4 * b) * 2 ^ (2 * b) :=
          Nat.mul_le_mul_left _ (by rw [← h2]; exact hsq)
      _ = 2 ^ (6 * b) := by
          rw [← pow_add, show 4 * b + 2 * b = 6 * b by omega]
  have h6 : 2 ^ (6 * b) ≤ 2 ^ (6 * wordBits n L) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hfin : 2 ^ (6 * wordBits n L) < 2 ^ (6 * wordBits n L + 1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  linarith

/-! ## Total signed score width

The integer score of `CleanScoreFixed` is a signed sum of at most
`n3 + n3 + 6(h-L)` table entries times counts. With each entry `< 2^(7W)`
and `2n3 + 6(h-L) ≤ 8(n+L) ≤ 2^W`, the score fits in `8W` bits.
-/

/-- Width of the total signed score: `|approxScore| < 2^(9·W)` (at most 9
words), for the concrete table `ℓ j = logTable (n+L) j` and any positive
candidate with `n3 ≤ n`, `h ≤ n+L+2`. -/
theorem approxScore_width {ι : Type} [DecidableEq ι]
    (E : Finset ι) (N3 a : ι → ℕ) (n L n3 h Lc : ℕ)
    (hn : 1 ≤ n) (hL : 2 ≤ L)
    (hN3sum : ∑ e ∈ E, N3 e = n3)
    (ha : ∀ e ∈ E, 1 ≤ a e) (hacap : ∀ e ∈ E, a e ≤ precisionParam n L)
    (hh : 1 ≤ h) (hH : h ≤ precisionParam n L)
    (hn3 : n3 ≤ n) (hLc : Lc ≤ h) :
    |((approxScore E N3 a (fun j => (logTableCapped n L j : ℤ)) n3 h Lc : ℤ) : ℝ)|
      < 2 ^ (9 * wordBits n L) := by
  have hP : (0:ℝ) < 2 ^ (7 * wordBits n L) := by positivity
  have h3 : 2 ≤ precisionParam n L := by unfold precisionParam; omega
  have hentry : ∀ j, 1 ≤ j → j ≤ precisionParam n L →
      (logTableCapped n L j : ℝ) < 2 ^ (7 * wordBits n L) := by
    intro j hj hjH
    have hlt : logTableCapped n L j < 2 ^ (7 * wordBits n L) :=
      capped_entry_fit n L (precisionParam n L) j hn hL le_rfl hj
        (le_trans hjH (le_max_right _ _))
    exact_mod_cast hlt
  have hcast : ((approxScore E N3 a (fun j => (logTableCapped n L j : ℤ)) n3 h Lc : ℤ) : ℝ)
      = (∑ e ∈ E, N3 e * (logTableCapped n L (a e) : ℝ))
        - n3 * (logTableCapped n L h : ℝ)
        - 6 * (h - Lc) * (logTableCapped n L 2 : ℝ) := by
    unfold approxScore
    push_cast
    ring
  rw [hcast]
  have hN3sumR : (∑ e ∈ E, (N3 e : ℝ)) = (n3 : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hN3sum
    push_cast at this
    exact this
  have hsum : |∑ e ∈ E, N3 e * (logTableCapped n L (a e) : ℝ)| ≤ (n3 : ℝ) * 2 ^ (7 * wordBits n L) := by
    calc |∑ e ∈ E, N3 e * (logTableCapped n L (a e) : ℝ)|
        ≤ ∑ e ∈ E, |N3 e * (logTableCapped n L (a e) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ E, (N3 e : ℝ) * 2 ^ (7 * wordBits n L) := by
        apply Finset.sum_le_sum
        intro e he
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (le_of_lt (hentry (a e) (ha e he) (by have := hacap e he; omega))) (by positivity)
      _ = (n3 : ℝ) * 2 ^ (7 * wordBits n L) := by
        rw [← Finset.sum_mul, hN3sumR]
  have hheight : |n3 * (logTableCapped n L h : ℝ)| ≤ (n3 : ℝ) * 2 ^ (7 * wordBits n L) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_of_lt (hentry h hh hH)) (by positivity)
  have htwo : |6 * (h - Lc) * (logTableCapped n L 2 : ℝ)|
      ≤ 6 * ((h:ℝ) - Lc) * 2 ^ (7 * wordBits n L) := by
    have hnonneg : (0:ℝ) ≤ 6 * ((h:ℝ) - Lc) := by
      have : (Lc:ℝ) ≤ h := by exact_mod_cast hLc
      nlinarith
    have hle : (logTableCapped n L 2 : ℝ) ≤ 2 ^ (7 * wordBits n L) :=
      le_of_lt (hentry 2 (by omega) (by omega))
    calc |6 * (h - Lc) * (logTableCapped n L 2 : ℝ)|
        = 6 * ((h:ℝ) - Lc) * (logTableCapped n L 2 : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
      _ ≤ 6 * ((h:ℝ) - Lc) * 2 ^ (7 * wordBits n L) :=
          mul_le_mul_of_nonneg_left hle hnonneg
  have htri : |(∑ e ∈ E, N3 e * (logTableCapped n L (a e) : ℝ))
        - n3 * (logTableCapped n L h : ℝ)
        - 6 * (h - Lc) * (logTableCapped n L 2 : ℝ)|
      ≤ |∑ e ∈ E, N3 e * (logTableCapped n L (a e) : ℝ)|
        + |n3 * (logTableCapped n L h : ℝ)|
        + |6 * (h - Lc) * (logTableCapped n L 2 : ℝ)| := by
    have heq : (∑ e ∈ E, N3 e * (logTableCapped n L (a e) : ℝ))
          - n3 * (logTableCapped n L h : ℝ)
          - 6 * (h - Lc) * (logTableCapped n L 2 : ℝ)
        = (∑ e ∈ E, N3 e * (logTableCapped n L (a e) : ℝ))
          + (-(n3 * (logTableCapped n L h : ℝ)))
          + (-(6 * (h - Lc) * (logTableCapped n L 2 : ℝ))) := by ring
    rw [heq]
    have a1 := abs_add_le
      ((∑ e ∈ E, N3 e * (logTableCapped n L (a e) : ℝ))
        + (-(n3 * (logTableCapped n L h : ℝ))))
      (-(6 * (h - Lc) * (logTableCapped n L 2 : ℝ)))
    rw [abs_neg] at a1
    have a2 := abs_add_le
      (∑ e ∈ E, N3 e * (logTableCapped n L (a e) : ℝ))
      (-(n3 * (logTableCapped n L h : ℝ)))
    rw [abs_neg] at a2
    linarith
  have hcoef : 2 * (n3 : ℝ) + 6 * ((h:ℝ) - Lc) ≤ 8 * ((n:ℝ) + L) := by
    have h1 : (n3 : ℝ) ≤ n := by exact_mod_cast hn3
    have h2 : (h : ℝ) ≤ n + L := by
      have := hH
      unfold precisionParam at this
      exact_mod_cast this
    have h3 : (Lc : ℝ) ≤ h := by exact_mod_cast hLc
    nlinarith
  have hmain : |(∑ e ∈ E, N3 e * (logTableCapped n L (a e) : ℝ))
        - n3 * (logTableCapped n L h : ℝ)
        - 6 * (h - Lc) * (logTableCapped n L 2 : ℝ)|
      ≤ 8 * ((n:ℝ) + L) * 2 ^ (7 * wordBits n L) := by
    calc _ ≤ _ + _ + _ := htri
      _ ≤ (n3 : ℝ) * 2 ^ (7 * wordBits n L) + (n3 : ℝ) * 2 ^ (7 * wordBits n L)
            + 6 * ((h:ℝ) - Lc) * 2 ^ (7 * wordBits n L) := by
          gcongr
      _ = (2 * (n3 : ℝ) + 6 * ((h:ℝ) - Lc)) * 2 ^ (7 * wordBits n L) := by ring
      _ ≤ 8 * ((n:ℝ) + L) * 2 ^ (7 * wordBits n L) := by
          apply mul_le_mul_of_nonneg_right hcoef (by positivity)
  have h8 : 8 * ((n:ℝ) + L) ≤ 2 ^ wordBits n L := by exact_mod_cast eight_mul_le_word n L hL
  calc |(∑ e ∈ E, N3 e * (logTableCapped n L (a e) : ℝ))
        - n3 * (logTableCapped n L h : ℝ)
        - 6 * (h - Lc) * (logTableCapped n L 2 : ℝ)|
      ≤ 8 * ((n:ℝ) + L) * 2 ^ (7 * wordBits n L) := hmain
    _ ≤ 2 ^ wordBits n L * 2 ^ (7 * wordBits n L) := by
        apply mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = 2 ^ (8 * wordBits n L) := by
        rw [← pow_add, show wordBits n L + 7 * wordBits n L = 8 * wordBits n L by ring]
    _ < 2 ^ (9 * wordBits n L) := by
        apply pow_lt_pow_right₀
        · norm_num
        · have : 0 < wordBits n L := by unfold wordBits; omega
          omega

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
